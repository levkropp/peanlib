import Replay

namespace FaulFixedRowBalance3Linked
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
s 357
* 358 4
s 359
= 24 360
imp 361 8
all 362
imp 363 8
* 2 360
+ 365 22
= 12 366
imp 367 8
all 368
imp 369 8
imp 370 8
imp 364 371
imp 372 8
= 43 357
imp 374 8
all 375
imp 376 8
* 66 74
s 378
= 50 379
imp 380 8
all 381
imp 382 8
* 2 379
+ 384 12
= 100 385
imp 386 8
all 387
imp 388 8
imp 389 8
imp 383 390
imp 391 8
+ 358 2
= 393 44
imp 394 8
all 395
imp 396 8
imp 397 91
= 93 357
imp 399 8
all 400
imp 401 8
= 99 357
= 50 357
imp 404 8
all 405
imp 406 8
imp 407 155
all 408
all 409
= 159 360
imp 411 8
all 412
imp 413 8
+ 365 44
= 12 415
imp 416 8
all 417
imp 418 8
imp 419 8
imp 414 420
imp 421 8
imp 422 8
imp 410 423
imp 424 8
imp 425 8
imp 115 426
imp 427 8
imp 428 8
all 429
imp 430 8
imp 431 8
all 432
imp 433 8
imp 434 270
imp 435 8
imp 436 8
imp 403 437
imp 438 8
imp 439 8
all 440
imp 441 8
imp 442 8
all 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 448 8
all 449
imp 450 8
imp 402 451
imp 452 8
imp 398 453
imp 454 8
imp 455 293
imp 456 8
imp 457 8
imp 392 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
imp 466 324
imp 467 8
imp 468 8
imp 65 469
imp 470 8
imp 471 8
all 472
imp 473 8
imp 474 8
all 475
imp 476 8
imp 377 477
all 478
imp 479 8
imp 373 480
imp 481 8
imp 482 8
imp 21 483
imp 484 8
imp 485 8
all 486
imp 487 8
imp 488 8
all 489
imp 490 8
* 1 44
s 492
= 196 493
imp 494 8
all 495
imp 496 8
* 2 493
+ 498 25
= 232 499
imp 500 8
all 501
imp 502 8
imp 503 8
imp 497 504
imp 505 8
* 102 44
s 507
= 24 508
imp 509 8
all 510
imp 511 8
* 2 508
+ 513 22
= 232 514
imp 515 8
all 516
imp 517 8
imp 518 8
imp 512 519
imp 520 8
* 357 44
s 522
= 50 523
imp 524 8
all 525
imp 526 8
* 2 523
+ 528 12
= 232 529
imp 530 8
all 531
imp 532 8
imp 533 8
imp 527 534
imp 535 8
* 1 22
+ 0 537
* 357 12
+ 538 539
* 357 4
+ 540 541
= 2 542
imp 536 543
imp 521 544
imp 506 545
imp 491 546
all 547
all 548
all 549
all 550
all 551
all 552
+ 22 2
s 358
= 554 555
imp 556 8
all 557
imp 558 8
* 66 4
s 560
= 196 561
imp 562 8
all 563
imp 564 8
* 2 561
+ 566 25
= 12 567
imp 568 8
all 569
imp 570 8
imp 571 8
imp 565 572
imp 573 8
= 43 232
imp 575 8
all 576
imp 577 8
v n20
* 66 579
s 580
= 50 581
imp 582 8
all 583
imp 584 8
v n21
* 2 581
+ 587 12
= 586 588
imp 589 8
all 590
imp 591 8
imp 592 8
imp 585 593
imp 594 8
imp 595 296
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 8
all 601
imp 602 8
imp 603 324
imp 604 8
imp 605 8
imp 65 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 578 614
all 615
imp 616 8
imp 574 617
imp 618 8
imp 619 8
imp 21 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 8
all 626
imp 627 8
= 24 561
imp 629 8
all 630
imp 631 8
+ 566 22
= 12 633
imp 634 8
all 635
imp 636 8
imp 637 8
imp 632 638
imp 639 8
* 66 116
s 641
= 50 642
imp 643 8
all 644
imp 645 8
v n19
* 2 642
+ 648 12
= 647 649
imp 650 8
all 651
imp 652 8
imp 653 8
imp 646 654
imp 655 8
imp 656 296
imp 657 8
imp 658 8
all 659
imp 660 8
imp 661 8
all 662
imp 663 8
imp 664 324
imp 665 8
imp 666 8
imp 65 667
imp 668 8
imp 669 8
all 670
imp 671 8
imp 672 8
all 673
imp 674 8
imp 578 675
all 676
imp 677 8
imp 640 678
imp 679 8
imp 680 8
imp 21 681
imp 682 8
imp 683 8
all 684
imp 685 8
imp 686 8
all 687
imp 688 8
v n9
* 12 690
+ 2 691
= 4 692
imp 689 693
imp 628 694
imp 559 695
all 696
all 697
all 698
+ 233 2
* 1 84
s 701
= 700 702
imp 703 8
all 704
imp 705 8
* 2 702
+ 707 232
= 67 708
imp 709 8
all 710
imp 711 8
imp 712 8
imp 706 713
imp 714 8
* 102 84
s 716
= 159 717
imp 718 8
all 719
imp 720 8
* 2 717
+ 722 44
= 67 723
imp 724 8
all 725
imp 726 8
imp 727 8
imp 721 728
imp 729 8
* 357 84
s 731
= 196 732
imp 733 8
all 734
imp 735 8
* 2 732
+ 737 25
= 67 738
imp 739 8
all 740
imp 741 8
imp 742 8
imp 736 743
imp 744 8
* 1 98
s 746
= 24 747
imp 748 8
all 749
imp 750 8
* 2 747
+ 752 22
= 690 753
imp 754 8
all 755
imp 756 8
imp 757 8
imp 751 758
imp 759 8
* 102 98
s 761
= 50 762
imp 763 8
all 764
imp 765 8
* 2 762
+ 767 12
= 690 768
imp 769 8
all 770
imp 771 8
imp 772 8
imp 766 773
imp 774 8
* 357 98
s 776
= 43 777
imp 778 8
all 779
imp 780 8
* 2 777
+ 782 4
= 690 783
imp 784 8
all 785
imp 786 8
imp 787 8
imp 781 788
imp 789 8
+ 0 492
* 357 25
+ 791 792
* 357 22
+ 793 794
* 1 12
+ 0 796
+ 797 541
* 357 2
+ 798 799
* 357 232
+ 800 801
= 795 802
imp 790 803
imp 775 804
imp 760 805
imp 745 806
imp 730 807
imp 715 808
imp 699 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
all 819
all 820
imp 553 821
imp 356 822"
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
s 365
* 366 1
s 367
= 32 368
imp 369 17
all 370
imp 371 17
* 3 368
+ 373 30
= 0 374
imp 375 17
all 376
imp 377 17
imp 378 17
imp 372 379
imp 380 17
= 51 365
imp 382 17
all 383
imp 384 17
* 74 82
s 386
= 58 387
imp 388 17
all 389
imp 390 17
* 3 387
+ 392 0
= 108 393
imp 394 17
all 395
imp 396 17
imp 397 17
imp 391 398
imp 399 17
+ 366 3
= 401 52
imp 402 17
all 403
imp 404 17
imp 405 99
= 101 365
imp 407 17
all 408
imp 409 17
= 107 365
= 58 365
imp 412 17
all 413
imp 414 17
imp 415 163
all 416
all 417
= 167 368
imp 419 17
all 420
imp 421 17
+ 373 52
= 0 423
imp 424 17
all 425
imp 426 17
imp 427 17
imp 422 428
imp 429 17
imp 430 17
imp 418 431
imp 432 17
imp 433 17
imp 123 434
imp 435 17
imp 436 17
all 437
imp 438 17
imp 439 17
all 440
imp 441 17
imp 442 278
imp 443 17
imp 444 17
imp 411 445
imp 446 17
imp 447 17
all 448
imp 449 17
imp 450 17
all 451
imp 452 17
imp 453 17
all 454
imp 455 17
imp 456 17
all 457
imp 458 17
imp 410 459
imp 460 17
imp 406 461
imp 462 17
imp 463 301
imp 464 17
imp 465 17
imp 400 466
imp 467 17
imp 468 17
all 469
imp 470 17
imp 471 17
all 472
imp 473 17
imp 474 331
imp 475 17
imp 476 17
imp 73 477
imp 478 17
imp 479 17
all 480
imp 481 17
imp 482 17
all 483
imp 484 17
imp 385 485
all 486
imp 487 17
imp 381 488
imp 489 17
imp 490 17
imp 29 491
imp 492 17
imp 493 17
all 494
imp 495 17
imp 496 17
all 497
imp 498 17
* 12 52
s 500
= 204 501
imp 502 17
all 503
imp 504 17
* 3 501
+ 506 33
= 240 507
imp 508 17
all 509
imp 510 17
imp 511 17
imp 505 512
imp 513 17
* 110 52
s 515
= 32 516
imp 517 17
all 518
imp 519 17
* 3 516
+ 521 30
= 240 522
imp 523 17
all 524
imp 525 17
imp 526 17
imp 520 527
imp 528 17
* 365 52
s 530
= 58 531
imp 532 17
all 533
imp 534 17
* 3 531
+ 536 0
= 240 537
imp 538 17
all 539
imp 540 17
imp 541 17
imp 535 542
imp 543 17
* 12 30
+ 11 545
* 365 0
+ 546 547
* 365 1
+ 548 549
= 3 550
imp 544 551
imp 529 552
imp 514 553
imp 499 554
all 555
all 556
all 557
all 558
all 559
all 560
imp 561 561
* 74 124
s 563
= 58 564
imp 565 17
all 566
imp 567 17
v n19
* 3 564
+ 570 0
= 569 571
imp 572 17
all 573
imp 574 17
imp 575 17
imp 568 576
imp 577 17
imp 578 466
imp 579 17
imp 580 17
all 581
imp 582 17
imp 583 17
all 584
imp 585 17
imp 586 331
imp 587 17
imp 588 17
imp 73 589
imp 590 17
imp 591 17
all 592
imp 593 17
imp 594 17
all 595
imp 596 17
imp 385 597
all 598
imp 599 17
imp 381 600
imp 601 17
imp 602 17
imp 29 603
imp 604 17
imp 605 17
all 606
imp 607 17
imp 608 17
all 609
imp 610 17
imp 611 17
all 612
* 74 569
s 614
= 58 615
imp 616 17
all 617
imp 618 17
v n20
* 3 615
+ 621 0
= 620 622
imp 623 17
all 624
imp 625 17
imp 626 17
imp 619 627
imp 628 17
imp 629 466
imp 630 17
imp 631 17
all 632
imp 633 17
imp 634 17
all 635
imp 636 17
imp 637 331
imp 638 17
imp 639 17
imp 73 640
imp 641 17
imp 642 17
all 643
imp 644 17
imp 645 17
all 646
imp 647 17
imp 56 648
all 649
imp 650 17
imp 49 651
imp 652 17
imp 653 17
imp 29 654
imp 655 17
imp 656 17
all 657
imp 658 17
imp 659 17
all 660
imp 661 17
imp 662 17
all 663
imp 664 17
* 74 620
s 666
= 58 667
imp 668 17
all 669
imp 670 17
v n21
* 3 667
+ 673 0
= 672 674
imp 675 17
all 676
imp 677 17
imp 678 17
imp 671 679
imp 680 17
imp 681 304
imp 682 17
imp 683 17
all 684
imp 685 17
imp 686 17
all 687
imp 688 17
imp 689 331
imp 690 17
imp 691 17
imp 73 692
imp 693 17
imp 694 17
all 695
imp 696 17
imp 697 17
all 698
imp 699 17
imp 56 700
all 701
imp 702 17
imp 49 703
imp 704 17
imp 705 17
imp 29 706
imp 707 17
imp 708 17
all 709
imp 710 17
imp 711 17
all 712
imp 713 17
imp 714 17
all 715
imp 716 17
all 717
v n22
= 719 84
imp 720 17
all 721
imp 722 17
imp 723 17
imp 81 724
imp 725 17
imp 726 304
imp 727 17
imp 728 17
all 729
imp 730 17
imp 731 17
all 732
imp 733 17
imp 734 331
imp 735 17
imp 736 17
imp 73 737
imp 738 17
imp 739 17
all 740
imp 741 17
imp 742 17
all 743
imp 744 17
imp 56 745
all 746
imp 747 17
imp 49 748
imp 749 17
imp 750 17
imp 29 751
imp 752 17
imp 753 17
all 754
imp 755 17
imp 756 17
all 757
imp 758 17
imp 759 17
all 760
imp 761 17
all 762
all 763
v n9
hyp
mp 363 766 766
spec 362 92 767
spec 764 765 768
spec 718 365 769
spec 665 365 770
* 12 240
+ 11 772
+ 773 530
* 365 33
+ 774 775
v n7
* 365 777
+ 550 778
= 776 779
v n17
* 74 781
s 782
= 58 783
imp 784 17
all 785
imp 786 17
* 3 783
+ 788 0
= 124 789
imp 790 17
all 791
imp 792 17
imp 793 17
imp 787 794
imp 795 17
imp 796 466
imp 797 17
imp 798 17
all 799
imp 800 17
imp 801 17
all 802
imp 803 17
imp 804 331
imp 805 17
imp 806 17
imp 73 807
imp 808 17
imp 809 17
all 810
imp 811 17
imp 812 17
all 813
imp 814 17
imp 385 815
all 816
imp 817 17
imp 381 818
imp 819 17
imp 820 17
imp 29 821
imp 822 17
imp 823 17
all 824
imp 825 17
imp 826 17
all 827
imp 828 17
imp 829 17
all 830
imp 56 597
all 832
imp 833 17
imp 49 834
imp 835 17
imp 836 17
imp 29 837
imp 838 17
imp 839 17
all 840
imp 841 17
imp 842 17
all 843
imp 844 17
imp 845 17
all 846
imp 847 17
imp 629 304
imp 849 17
imp 850 17
all 851
imp 852 17
imp 853 17
all 854
imp 855 17
imp 856 331
imp 857 17
imp 858 17
imp 73 859
imp 860 17
imp 861 17
all 862
imp 863 17
imp 864 17
all 865
imp 866 17
imp 56 867
all 868
imp 869 17
imp 49 870
imp 871 17
imp 872 17
imp 29 873
imp 874 17
imp 875 17
all 876
imp 877 17
imp 878 17
all 879
imp 880 17
imp 881 17
all 882
imp 883 17
all 884
= 672 84
imp 886 17
all 887
imp 888 17
imp 889 17
imp 81 890
imp 891 17
imp 892 304
imp 893 17
imp 894 17
all 895
imp 896 17
imp 897 17
all 898
imp 899 17
imp 900 331
imp 901 17
imp 902 17
imp 73 903
imp 904 17
imp 905 17
all 906
imp 907 17
imp 908 17
all 909
imp 910 17
imp 56 911
all 912
imp 913 17
imp 49 914
imp 915 17
imp 916 17
imp 29 917
imp 918 17
imp 919 17
all 920
imp 921 17
imp 922 17
all 923
imp 924 17
imp 925 17
all 926
imp 927 17
all 928
all 929
spec 362 765 767
spec 930 106 931
spec 885 365 932
spec 848 365 933
* 12 777
+ 11 935
* 365 240
+ 936 937
+ 938 530
* 12 33
+ 11 940
* 365 30
+ 941 942
+ 943 547
* 365 106
+ 944 945
= 939 946
* 12 106
+ 11 948
+ 949 778
+ 950 937
= 951 3
= 0 3
+ 3 945
* 365 765
+ 3 955
+ 11 500
+ 957 775
+ 958 942
+ 959 955
= 956 960
= 3 1
* 365 92
s 963
= 32 964
imp 965 17
all 966
imp 967 17
* 3 964
+ 969 30
= 75 970
imp 971 17
all 972
imp 973 17
imp 974 17
imp 968 975
imp 976 17
* 110 92
s 978
= 204 979
imp 980 17
all 981
imp 982 17
* 3 979
+ 984 33
= 75 985
imp 986 17
all 987
imp 988 17
imp 989 17
imp 983 990
imp 991 17
* 12 92
s 993
= 167 994
imp 995 17
all 996
imp 997 17
* 3 994
+ 999 52
= 75 1000
imp 1001 17
all 1002
imp 1003 17
imp 1004 17
imp 998 1005
imp 1006 17
+ 241 3
* 12 75
s 1009
= 1008 1010
imp 1011 17
all 1012
imp 1013 17
* 3 1010
+ 1015 240
= 82 1016
imp 1017 17
all 1018
imp 1019 17
imp 1020 17
imp 1014 1021
imp 1022 17
* 110 75
s 1024
= 167 1025
imp 1026 17
all 1027
imp 1028 17
* 3 1025
+ 1030 52
= 82 1031
imp 1032 17
all 1033
imp 1034 17
imp 1035 17
imp 1029 1036
imp 1037 17
* 365 75
s 1039
= 204 1040
imp 1041 17
all 1042
imp 1043 17
* 3 1040
+ 1045 33
= 82 1046
imp 1047 17
all 1048
imp 1049 17
imp 1050 17
imp 1044 1051
imp 1052 17
= 3 959
imp 1053 1054
imp 1038 1055
imp 1023 1056
imp 611 1057
imp 385 648
all 1059
imp 1060 17
imp 381 1061
imp 1062 17
imp 1063 17
imp 29 1064
imp 1065 17
imp 1066 17
all 1067
imp 1068 17
imp 1069 17
all 1070
imp 1071 17
s 777
+ 1073 3
* 12 82
s 1075
= 1074 1076
imp 1077 17
all 1078
imp 1079 17
* 3 1076
+ 1081 777
= 108 1082
imp 1083 17
all 1084
imp 1085 17
imp 1086 17
imp 1080 1087
imp 1088 17
* 110 82
s 1090
= 1008 1091
imp 1092 17
all 1093
imp 1094 17
* 3 1091
+ 1096 240
= 108 1097
imp 1098 17
all 1099
imp 1100 17
imp 1101 17
imp 1095 1102
imp 1103 17
* 365 82
s 1105
= 58 1106
imp 1107 17
all 1108
imp 1109 17
* 3 1106
+ 1111 0
= 108 1112
imp 1113 17
all 1114
imp 1115 17
imp 1116 17
imp 1110 1117
imp 1118 17
+ 774 549
= 3 1120
imp 1119 1121
imp 1104 1122
imp 1089 1123
imp 1072 1124
all 1125
imp 681 466
imp 1127 17
imp 1128 17
all 1129
imp 1130 17
imp 1131 17
all 1132
imp 1133 17
imp 1134 331
imp 1135 17
imp 1136 17
imp 73 1137
imp 1138 17
imp 1139 17
all 1140
imp 1141 17
imp 1142 17
all 1143
imp 1144 17
imp 385 1145
all 1146
imp 1147 17
imp 381 1148
imp 1149 17
imp 1150 17
imp 29 1151
imp 1152 17
imp 1153 17
all 1154
imp 1155 17
imp 1156 17
all 1157
imp 1158 17
s 106
+ 1160 3
* 12 108
s 1162
= 1161 1163
imp 1164 17
all 1165
imp 1166 17
v n14
* 3 1163
+ 1169 106
= 1168 1170
imp 1171 17
all 1172
imp 1173 17
imp 1174 17
imp 1167 1175
imp 1176 17
* 110 108
s 1178
= 32 1179
imp 1180 17
all 1181
imp 1182 17
* 3 1179
+ 1184 30
= 1168 1185
imp 1186 17
all 1187
imp 1188 17
imp 1189 17
imp 1183 1190
imp 1191 17
* 365 108
s 1193
= 58 1194
imp 1195 17
all 1196
imp 1197 17
* 3 1194
+ 1199 0
= 1168 1200
imp 1201 17
all 1202
imp 1203 17
imp 1204 17
imp 1198 1205
imp 1206 17
+ 936 547
+ 1208 549
= 3 1209
imp 1207 1210
imp 1192 1211
imp 1177 1212
imp 1159 1213
all 1214
all 1215
* 74 672
s 1217
= 58 1218
imp 1219 17
all 1220
imp 1221 17
* 3 1218
+ 1223 0
= 719 1224
imp 1225 17
all 1226
imp 1227 17
imp 1228 17
imp 1222 1229
imp 1230 17
imp 1231 466
imp 1232 17
imp 1233 17
all 1234
imp 1235 17
imp 1236 17
all 1237
imp 1238 17
imp 1239 331
imp 1240 17
imp 1241 17
imp 73 1242
imp 1243 17
imp 1244 17
all 1245
imp 1246 17
imp 1247 17
all 1248
imp 1249 17
imp 385 1250
all 1251
imp 1252 17
imp 381 1253
imp 1254 17
imp 1255 17
imp 29 1256
imp 1257 17
imp 1258 17
all 1259
imp 1260 17
imp 1261 17
all 1262
imp 1263 17
* 12 1168
s 1265
= 204 1266
imp 1267 17
all 1268
imp 1269 17
v n15
* 3 1266
+ 1272 33
= 1271 1273
imp 1274 17
all 1275
imp 1276 17
imp 1277 17
imp 1270 1278
imp 1279 17
* 110 1168
s 1281
= 32 1282
imp 1283 17
all 1284
imp 1285 17
* 3 1282
+ 1287 30
= 1271 1288
imp 1289 17
all 1290
imp 1291 17
imp 1292 17
imp 1286 1293
imp 1294 17
* 365 1168
s 1296
= 58 1297
imp 1298 17
all 1299
imp 1300 17
* 3 1297
+ 1302 0
= 1271 1303
imp 1304 17
all 1305
imp 1306 17
imp 1307 17
imp 1301 1308
imp 1309 17
imp 1310 551
imp 1295 1311
imp 1280 1312
imp 1264 1313
all 1314
all 1315
all 1316
v n23
= 1318 393
imp 1319 17
all 1320
imp 1321 17
imp 1322 17
imp 391 1323
imp 1324 17
imp 1325 466
imp 1326 17
imp 1327 17
all 1328
imp 1329 17
imp 1330 17
all 1331
imp 1332 17
imp 1333 331
imp 1334 17
imp 1335 17
imp 73 1336
imp 1337 17
imp 1338 17
all 1339
imp 1340 17
imp 1341 17
all 1342
imp 1343 17
imp 385 1344
all 1345
imp 1346 17
imp 381 1347
imp 1348 17
imp 1349 17
imp 29 1350
imp 1351 17
imp 1352 17
all 1353
imp 1354 17
imp 1355 17
all 1356
imp 1357 17
= 168 507
imp 1359 17
all 1360
imp 1361 17
imp 1362 17
imp 505 1363
imp 1364 17
= 168 522
imp 1366 17
all 1367
imp 1368 17
imp 1369 17
imp 520 1370
imp 1371 17
= 168 537
imp 1373 17
all 1374
imp 1375 17
imp 1376 17
imp 535 1377
imp 1378 17
imp 1379 551
imp 1372 1380
imp 1365 1381
imp 1358 1382
all 1383
all 1384
all 1385
all 1386
mp 561 766 766
spec 560 92 1388
spec 1387 765 1389
spec 1317 33 1390
spec 1216 30 1391
spec 1126 0 1392
spec 1058 3 1393
mp 829 1394 766
mp 1007 1395 766
mp 992 1396 766
mp 977 1397 766
refl 3
law 1399
subst 962 3 944 1398 1400
refl 946
law 1402
subst 961 944 3 1401 1403
= 204 368
imp 1405 17
all 1406
imp 1407 17
+ 373 33
= 0 1409
imp 1410 17
all 1411
imp 1412 17
imp 1413 17
imp 1408 1414
imp 1415 17
imp 1416 1061
imp 1417 17
imp 1418 17
imp 29 1419
imp 1420 17
imp 1421 17
all 1422
imp 1423 17
imp 1424 17
all 1425
imp 1426 17
+ 365 3
s 366
= 1428 1429
imp 1430 17
all 1431
imp 1432 17
imp 430 1148
imp 1434 17
imp 1435 17
imp 29 1436
imp 1437 17
imp 1438 17
all 1439
imp 1440 17
imp 1441 17
all 1442
imp 1443 17
= 0 956
imp 611 1445
imp 1444 1446
imp 1433 1447
imp 1416 1253
imp 1449 17
imp 1450 17
imp 29 1451
imp 1452 17
imp 1453 17
all 1454
imp 1455 17
imp 1456 17
all 1457
imp 1458 17
+ 3 963
= 1 1460
imp 1072 1461
imp 1459 1462
imp 1433 1463
all 1464
+ 30 3
= 1466 1429
imp 1467 17
all 1468
imp 1469 17
* 74 1
s 1471
= 204 1472
imp 1473 17
all 1474
imp 1475 17
* 3 1472
+ 1477 33
= 0 1478
imp 1479 17
all 1480
imp 1481 17
imp 1482 17
imp 1476 1483
imp 1484 17
= 51 240
imp 1486 17
all 1487
imp 1488 17
* 74 719
s 1490
= 58 1491
imp 1492 17
all 1493
imp 1494 17
* 3 1491
+ 1496 0
= 1318 1497
imp 1498 17
all 1499
imp 1500 17
imp 1501 17
imp 1495 1502
imp 1503 17
imp 1504 304
imp 1505 17
imp 1506 17
all 1507
imp 1508 17
imp 1509 17
all 1510
imp 1511 17
imp 1512 331
imp 1513 17
imp 1514 17
imp 73 1515
imp 1516 17
imp 1517 17
all 1518
imp 1519 17
imp 1520 17
all 1521
imp 1522 17
imp 1489 1523
all 1524
imp 1525 17
imp 1485 1526
imp 1527 17
imp 1528 17
imp 29 1529
imp 1530 17
imp 1531 17
all 1532
imp 1533 17
imp 1534 17
all 1535
imp 1536 17
= 32 1472
imp 1538 17
all 1539
imp 1540 17
+ 1477 30
= 0 1542
imp 1543 17
all 1544
imp 1545 17
imp 1546 17
imp 1541 1547
imp 1548 17
imp 1489 700
all 1550
imp 1551 17
imp 1549 1552
imp 1553 17
imp 1554 17
imp 29 1555
imp 1556 17
imp 1557 17
all 1558
imp 1559 17
imp 1560 17
all 1561
imp 1562 17
* 0 75
+ 3 1564
= 1 1565
imp 1563 1566
imp 1537 1567
imp 1470 1568
all 1569
all 1570
spec 1571 365 766
spec 1465 1 1572
spec 1448 3 1573
+ 365 110
= 1575 1429
spec 1431 110 766
= 1575 3
+ 12 12
+ 12 1579
+ 12 1580
+ 12 1581
= 3 1429
= 1429 3
+ 1581 12
= 1585 3
+ 1580 12
+ 12 1587
= 1588 13
= 1587 3
+ 1579 12
+ 12 1591
= 1592 13
+ 1579 3
+ 12 13
= 1594 1595
+ 12 1
+ 1597 3
+ 12 5
= 1598 1599
all 1600
spec 9 12 766
spec 1601 12 1602
spec 1596 12 1603
refl 1592
law 1605
subst 1593 1591 1580 1604 1606
+ 1580 3
+ 12 1594
= 1608 1609
spec 1601 1579 1602
spec 1610 12 1611
subst 1590 1592 1581 1607 1612
refl 1588
law 1614
subst 1589 1587 1581 1613 1615
+ 1581 3
+ 12 1608
= 1617 1618
spec 1601 1580 1602
spec 1619 12 1620
subst 1586 1588 1582 1616 1621
s 1581
= 3 1585
+ 1581 11
s 1625
s 3
= 1626 1627
add0 1581
law 1629
refl 1626
law 1631
subst 1628 1625 1581 1630 1632
addS 1581 11
law 1634
subst 1586 1626 1623 1633 1635
refl 1585
law 1637
subst 1624 1585 1623 1636 1638
= 1429 1627
= 366 3
s 1580
= 3 1587
+ 1580 11
s 1644
= 1645 1627
add0 1580
law 1647
refl 1645
law 1649
subst 1646 1644 1580 1648 1650
addS 1580 11
law 1652
subst 1590 1645 1642 1651 1653
refl 1587
law 1655
subst 1643 1587 1642 1654 1656
= 366 1627
= 365 3
s 1579
= 3 1591
= 1591 3
+ 1579 11
s 1663
= 1664 1627
add0 1579
law 1666
refl 1664
law 1668
subst 1665 1663 1579 1667 1669
addS 1579 11
law 1671
subst 1662 1664 1660 1670 1672
refl 1591
law 1674
subst 1661 1591 1660 1673 1675
= 365 1627
= 3 1579
= 1579 3
+ 12 11
s 1680
= 1681 1627
add0 12
law 1683
refl 1681
law 1685
subst 1682 1680 12 1684 1686
addS 12 11
law 1688
subst 1679 1681 110 1687 1689
refl 1579
law 1691
subst 1678 1579 110 1690 1692
refl 365
law 1694
subst 1677 110 1579 1693 1695
subst 1659 1660 1591 1676 1696
subst 1659 1591 1580 1604 1697
refl 366
law 1699
subst 1658 365 1580 1698 1700
subst 1641 1642 1587 1657 1701
subst 1641 1587 1581 1613 1702
refl 1429
law 1704
subst 1640 366 1581 1703 1705
subst 1584 1623 1585 1639 1706
subst 1584 1585 1582 1622 1707
subst 1583 1429 1582 1708 1705
+ 1580 1579
= 1710 3
+ 1579 1579
+ 12 1712
= 1713 13
spec 1596 1579 1603
refl 1713
law 1716
subst 1714 1712 1581 1715 1717
spec 1610 1579 1611
subst 1711 1713 1582 1718 1719
+ 1580 110
= 1721 1608
refl 1721
law 1723
subst 1722 110 1579 1693 1724
+ 3 110
= 1575 1726
refl 1575
law 1728
subst 1727 365 1580 1698 1729
subst 1578 1721 1710 1725 1730
subst 1578 1710 1582 1720 1731
subst 1578 1582 1429 1709 1732
mp 1576 1577 1733
intro 1734
mp 1433 1574 1735
mp 1427 1736 766
mp 829 1737 766
subst 953 954 946 1404 1738
= 3 0
= 1008 1106
imp 1741 17
all 1742
imp 1743 17
+ 1111 240
= 108 1745
imp 1746 17
all 1747
imp 1748 17
imp 1749 17
imp 1744 1750
imp 1751 17
= 1074 1091
imp 1753 17
all 1754
imp 1755 17
+ 1096 777
= 108 1757
imp 1758 17
all 1759
imp 1760 17
imp 1761 17
imp 1756 1762
imp 1763 17
= 1161 1076
imp 1765 17
all 1766
imp 1767 17
+ 1081 106
= 108 1769
imp 1770 17
all 1771
imp 1772 17
imp 1773 17
imp 1768 1774
imp 1775 17
s 765
+ 1777 3
= 1778 1163
imp 1779 17
all 1780
imp 1781 17
+ 1169 765
= 1168 1783
imp 1784 17
all 1785
imp 1786 17
imp 1787 17
imp 1782 1788
imp 1789 17
= 1161 1179
imp 1791 17
all 1792
imp 1793 17
+ 1184 106
= 1168 1795
imp 1796 17
all 1797
imp 1798 17
imp 1799 17
imp 1794 1800
imp 1801 17
= 1074 1194
imp 1803 17
all 1804
imp 1805 17
+ 1199 777
= 1168 1807
imp 1808 17
all 1809
imp 1810 17
imp 1811 17
imp 1806 1812
imp 1813 17
= 3 951
imp 1814 1815
imp 1802 1816
imp 1790 1817
imp 1159 1818
= 94 1266
imp 1820 17
all 1821
imp 1822 17
+ 1272 92
= 1271 1824
imp 1825 17
all 1826
imp 1827 17
imp 1828 17
imp 1823 1829
imp 1830 17
= 1778 1282
imp 1832 17
all 1833
imp 1834 17
+ 1287 765
= 1271 1836
imp 1837 17
all 1838
imp 1839 17
imp 1840 17
imp 1835 1841
imp 1842 17
* 12 765
+ 11 1844
+ 1845 945
+ 1846 549
= 3 1847
imp 1310 1848
imp 1843 1849
imp 1831 1850
imp 1264 1851
all 1852
imp 1504 466
imp 1854 17
imp 1855 17
all 1856
imp 1857 17
imp 1858 17
all 1859
imp 1860 17
imp 1861 331
imp 1862 17
imp 1863 17
imp 73 1864
imp 1865 17
imp 1866 17
all 1867
imp 1868 17
imp 1869 17
all 1870
imp 1871 17
imp 385 1872
all 1873
imp 1874 17
imp 381 1875
imp 1876 17
imp 1877 17
imp 29 1878
imp 1879 17
imp 1880 17
all 1881
imp 1882 17
imp 1883 17
all 1884
imp 1885 17
+ 205 3
* 12 1271
s 1888
= 1887 1889
imp 1890 17
all 1891
imp 1892 17
* 3 1889
+ 1894 75
= 168 1895
imp 1896 17
all 1897
imp 1898 17
imp 1899 17
imp 1893 1900
imp 1901 17
* 110 1271
s 1903
= 32 1904
imp 1905 17
all 1906
imp 1907 17
* 3 1904
+ 1909 30
= 168 1910
imp 1911 17
all 1912
imp 1913 17
imp 1914 17
imp 1908 1915
imp 1916 17
* 365 1271
s 1918
= 58 1919
imp 1920 17
all 1921
imp 1922 17
* 3 1919
+ 1924 0
= 168 1925
imp 1926 17
all 1927
imp 1928 17
imp 1929 17
imp 1923 1930
imp 1931 17
+ 11 993
+ 1933 547
+ 1934 549
= 3 1935
imp 1932 1936
imp 1917 1937
imp 1902 1938
imp 1886 1939
all 1940
all 1941
* 74 1318
s 1943
= 58 1944
imp 1945 17
all 1946
imp 1947 17
v n24
* 3 1944
+ 1950 0
= 1949 1951
imp 1952 17
all 1953
imp 1954 17
imp 1955 17
imp 1948 1956
imp 1957 17
imp 1958 466
imp 1959 17
imp 1960 17
all 1961
imp 1962 17
imp 1963 17
all 1964
imp 1965 17
imp 1966 331
imp 1967 17
imp 1968 17
imp 73 1969
imp 1970 17
imp 1971 17
all 1972
imp 1973 17
imp 1974 17
all 1975
imp 1976 17
imp 385 1977
all 1978
imp 1979 17
imp 381 1980
imp 1981 17
imp 1982 17
imp 29 1983
imp 1984 17
imp 1985 17
all 1986
imp 1987 17
imp 1988 17
all 1989
imp 1990 17
* 12 168
s 1992
= 204 1993
imp 1994 17
all 1995
imp 1996 17
* 3 1993
+ 1998 33
= 781 1999
imp 2000 17
all 2001
imp 2002 17
imp 2003 17
imp 1997 2004
imp 2005 17
* 110 168
s 2007
= 32 2008
imp 2009 17
all 2010
imp 2011 17
* 3 2008
+ 2013 30
= 781 2014
imp 2015 17
all 2016
imp 2017 17
imp 2018 17
imp 2012 2019
imp 2020 17
* 365 168
s 2022
= 58 2023
imp 2024 17
all 2025
imp 2026 17
* 3 2023
+ 2028 0
= 781 2029
imp 2030 17
all 2031
imp 2032 17
imp 2033 17
imp 2027 2034
imp 2035 17
imp 2036 551
imp 2021 2037
imp 2006 2038
imp 1991 2039
all 2040
all 2041
all 2042
v n25
= 2044 393
imp 2045 17
all 2046
imp 2047 17
imp 2048 17
imp 391 2049
imp 2050 17
imp 2051 466
imp 2052 17
imp 2053 17
all 2054
imp 2055 17
imp 2056 17
all 2057
imp 2058 17
imp 2059 331
imp 2060 17
imp 2061 17
imp 73 2062
imp 2063 17
imp 2064 17
all 2065
imp 2066 17
imp 2067 17
all 2068
imp 2069 17
imp 385 2070
all 2071
imp 2072 17
imp 381 2073
imp 2074 17
imp 2075 17
imp 29 2076
imp 2077 17
imp 2078 17
all 2079
imp 2080 17
imp 2081 17
all 2082
imp 2083 17
= 124 507
imp 2085 17
all 2086
imp 2087 17
imp 2088 17
imp 505 2089
imp 2090 17
= 124 522
imp 2092 17
all 2093
imp 2094 17
imp 2095 17
imp 520 2096
imp 2097 17
= 124 537
imp 2099 17
all 2100
imp 2101 17
imp 2102 17
imp 535 2103
imp 2104 17
imp 2105 551
imp 2098 2106
imp 2091 2107
imp 2084 2108
all 2109
all 2110
all 2111
all 2112
spec 560 82 1388
spec 2113 75 2114
spec 2043 777 2115
spec 1942 240 2116
spec 1853 52 2117
spec 1819 1 2118
mp 1427 2119 766
mp 1776 2120 766
mp 1764 2121 766
mp 1752 2122 766
refl 1
law 2124
subst 1740 1 939 2123 2125
subst 952 1 946 1739 2126
mp 947 766 2127
intro 2128
gen 2129
mp 831 934 2130
intro 2131
dne 2132
mp 780 766 2133
intro 2134
gen 2135
mp 613 771 2136
intro 2137
dne 2138
intro 2139
intro 2140
intro 2141
intro 2142
intro 2143
intro 2144
intro 2145
gen 2146
gen 2147
gen 2148
gen 2149
gen 2150
gen 2151
gen 2152
gen 2153
gen 2154
gen 2155
gen 2156
intro 2157
intro 2158
intro 2159
intro 766
mp 562 2160 2161
intro 2162
mp 364 2163 2161
intro 2164
+ 2 1627
+ 1 1627
+ 0 2167
= 2166 2168
imp 7 2169
all 2170
+ 5 11
+ 3 11
+ 1 2173
= 2172 2174
ind 7
+ 2 11
= 2177 3
+ 0 3
= 2 2179
+ 1 11
= 3 2181
add0 3
law 2183
refl 2173
law 2185
subst 2182 2173 3 2184 2186
refl 5
law 2188
subst 2180 3 2173 2187 2189
add0 5
law 2191
subst 2178 5 2174 2190 2192
mp 2175 2176 2193
+ 30 0
+ 2195 50
= 2196 3
s 4
+ 2195 1
s 2199
= 2200 3
s 6
+ 30 2
s 2203
= 2204 3
s 5
+ 0 2206
+ 30 313
= 2208 1466
+ 0 50
= 3 2210
addS 1 3
law 2212
refl 2167
law 2214
subst 2211 2167 2206 2213 2215
refl 2207
law 2217
subst 2209 2206 2167 2216 2218
= 3 2208
addS 0 5
law 2221
subst 2220 2207 2202 2222 2218
subst 2205 2207 2168 2219 2223
= 2200 1627
refl 2198
law 2226
subst 2225 4 6 766 2227
subst 2201 2202 2168 2224 2228
addS 2 3
law 2230
subst 2197 2198 2168 2229 2231
intro 2232
gen 2233
mp 2171 2194 2234
gen 2235
gen 2236
mp 10 2165 2237"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulFixedRowBalance3Linked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0)))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n12)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n11) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n16) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n16) * n1))) + n19)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n11) + n21) = n16) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n16 + n21) = n11) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n16 + n21) = n11) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n11) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n11) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n11) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n16) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n16) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n13)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n11) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n16) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n16) * n3))) + n19)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n11) + n21) = n16) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n16 + n21) = n11) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n16 + n21) = n11) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n11) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n11) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n11) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n16) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n16) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n12 = (n13 + (n11 * n4))))))))) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n10)) → False)) → False) → False)) → False) → ((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)) = ((((0 + ((Nat.succ 0) * n8)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n12)))) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n11)) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n16) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n16) * n1))) + n19)))) ∧ ((((∃ n21 : Nat, (((Nat.succ n11) + n21) = n16)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n16 + n21) = n11)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n16 + n21) = n11) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n11)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n11) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n11) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n16)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n16) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n18 = (n19 * n20)))))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))))))))))))))) → ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n11) * n15))) + n13)))) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n11)) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n16) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n16) * n3))) + n19)))) ∧ ((((∃ n21 : Nat, (((Nat.succ n11) + n21) = n16)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n16 + n21) = n11)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n16 + n21) = n11) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n11)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n11) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n11) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n16)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n16) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n18 = (n19 * n20)))))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))))))))))))))) → (n12 = (n13 + (n11 * n4))))))))) → (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)))) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n7)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n10)))) → ((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)) = ((((0 + ((Nat.succ 0) * n8)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))))))))))))))))))))))) :=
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
end FaulFixedRowBalance3Linked
