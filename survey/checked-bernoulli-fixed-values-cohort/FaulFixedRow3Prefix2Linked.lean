import Replay

namespace FaulFixedRow3Prefix2Linked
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
+ 419 2
= 420 22
imp 421 8
all 422
imp 423 8
imp 424 92
= 94 26
imp 426 8
all 427
imp 428 8
= 100 26
= 49 26
imp 431 8
all 432
imp 433 8
imp 434 155
all 435
all 436
* 419 4
s 438
= 24 439
imp 440 8
all 441
imp 442 8
* 2 439
+ 444 22
= 12 445
imp 446 8
all 447
imp 448 8
imp 449 8
imp 443 450
imp 451 8
imp 452 8
imp 437 453
imp 454 8
imp 455 8
imp 115 456
imp 457 8
imp 458 8
all 459
imp 460 8
imp 461 8
all 462
imp 463 8
imp 464 270
imp 465 8
imp 466 8
imp 430 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 429 481
imp 482 8
imp 425 483
imp 484 8
imp 485 293
imp 486 8
imp 487 8
imp 418 488
imp 489 8
imp 490 8
all 491
imp 492 8
imp 493 8
all 494
imp 495 8
imp 496 324
imp 497 8
imp 498 8
imp 67 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 504 8
all 505
imp 506 8
imp 47 507
all 508
imp 509 8
imp 403 510
imp 511 8
imp 512 8
imp 21 513
imp 514 8
imp 515 8
all 516
imp 517 8
imp 518 8
all 519
imp 520 8
* 1 52
s 522
= 231 523
imp 524 8
all 525
imp 526 8
* 2 523
+ 528 50
= 22 529
imp 530 8
all 531
imp 532 8
imp 533 8
imp 527 534
imp 535 8
* 25 52
s 537
= 49 538
imp 539 8
all 540
imp 541 8
* 2 538
+ 543 12
= 22 544
imp 545 8
all 546
imp 547 8
imp 548 8
imp 542 549
imp 550 8
* 1 12
+ 0 552
+ 553 27
= 2 554
imp 551 555
imp 536 556
imp 521 557
all 558
all 559
all 560
all 561
all 562
imp 391 563"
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
+ 17 89
* 39 17
+ 0 453
+ 454 89
* 88 17
+ 110 456
= 457 1
+ 5 17
+ 5 459
+ 5 460
* 39 110
+ 0 462
+ 463 456
= 1 464
= 464 1
+ 5 5
+ 5 467
+ 17 468
+ 17 17
+ 17 470
+ 110 471
= 472 1
+ 17 467
+ 5 474
+ 110 470
+ 17 476
= 477 25
= 476 1
+ 5 18
+ 110 17
+ 17 481
= 482 25
+ 110 1
+ 1 110
= 484 485
hyp
spec 15 17 487
spec 486 5 488
refl 480
law 490
subst 483 18 459 489 491
+ 110 25
+ 17 484
= 493 494
+ 112 8
+ 112 1
+ 5 497
= 496 498
all 499
spec 34 17 487
spec 500 5 501
spec 495 5 502
subst 479 480 460 492 503
refl 475
law 505
subst 478 474 460 504 506
spec 495 467 502
subst 473 475 461 507 508
= 457 484
= 456 1
+ 39 39
+ 39 512
* 513 5
* 513 17
= 515 1
* 512 5
+ 68 517
* 512 17
+ 453 519
= 520 1
+ 5 517
+ 17 519
= 523 25
= 519 1
+ 68 68
+ 453 453
= 527 1
+ 5 68
+ 17 453
= 530 25
spec 41 5 487
refl 529
law 533
subst 531 68 5 532 534
+ 1 453
= 527 536
refl 526
law 538
subst 537 68 5 532 539
subst 528 529 467 535 540
* 512 1
+ 40 40
= 542 543
+ 39 5
* 545 1
+ 40 44
= 546 547
all 548
spec 65 39 487
spec 549 39 550
spec 544 5 551
subst 525 526 467 541 552
refl 522
law 554
subst 524 517 467 553 555
+ 1 519
= 520 557
refl 518
law 559
subst 558 68 5 532 560
subst 521 522 468 556 561
* 513 1
+ 40 542
= 563 564
spec 549 512 550
spec 565 5 566
subst 516 518 468 562 567
* 1 17
= 456 569
= 88 1
+ 512 39
+ 512 1
+ 39 67
= 573 574
+ 545 1
+ 39 8
= 576 577
all 578
spec 23 39 487
spec 579 39 580
spec 575 39 581
s 512
= 1 572
= 572 1
+ 512 0
s 586
s 1
= 587 588
add0 512
law 590
refl 587
law 592
subst 589 586 512 591 593
addS 512 0
law 595
subst 585 587 583 594 596
refl 572
law 598
subst 584 572 583 597 599
= 88 588
= 1 512
= 512 1
+ 39 0
s 604
= 605 588
add0 39
law 607
refl 605
law 609
subst 606 604 39 608 610
addS 39 0
law 612
subst 603 605 87 611 613
refl 512
law 615
subst 602 512 87 614 616
refl 88
law 618
subst 601 87 512 617 619
subst 571 583 572 600 620
subst 571 572 513 582 621
refl 89
law 623
subst 570 88 513 622 624
subst 511 514 468 568 625
refl 452
law 627
subst 510 89 468 626 628
+ 1 456
= 464 630
= 463 1
+ 0 17
spec 3 17 487
= 463 2
spec 41 17 487
refl 454
law 637
subst 635 453 17 636 638
subst 632 633 17 634 639
refl 455
law 641
subst 631 454 17 640 642
subst 466 452 469 629 643
subst 466 469 461 509 644
subst 465 455 461 645 642
subst 458 469 461 509 629
subst 458 461 455 646 647
* 87 112
s 649
= 109 650
imp 651 71
all 652
imp 653 71
* 1 650
+ 655 17
= 84 656
imp 657 71
all 658
imp 659 71
imp 660 71
imp 654 661
imp 662 71
* 39 112
s 664
= 291 665
imp 666 71
all 667
imp 668 71
* 1 665
+ 670 110
= 84 671
imp 672 71
all 673
imp 674 71
imp 675 71
imp 669 676
imp 677 71
= 291 90
imp 679 71
all 680
imp 681 71
+ 95 110
= 17 683
imp 684 71
all 685
imp 686 71
imp 687 71
imp 682 688
imp 689 71
* 85 145
s 691
= 109 692
imp 693 71
all 694
imp 695 71
* 1 692
+ 697 17
= 128 698
imp 699 71
all 700
imp 701 71
imp 702 71
imp 696 703
imp 704 71
s 88
+ 706 1
= 707 84
imp 708 71
all 709
imp 710 71
imp 711 152
= 154 88
imp 713 71
all 714
imp 715 71
= 160 88
= 109 88
imp 718 71
all 719
imp 720 71
imp 721 215
all 722
all 723
* 706 5
s 725
= 86 726
imp 727 71
all 728
imp 729 71
* 1 726
+ 731 84
= 17 732
imp 733 71
all 734
imp 735 71
imp 736 71
imp 730 737
imp 738 71
imp 739 71
imp 724 740
imp 741 71
imp 742 71
imp 175 743
imp 744 71
imp 745 71
all 746
imp 747 71
imp 748 71
all 749
imp 750 71
imp 751 329
imp 752 71
imp 753 71
imp 717 754
imp 755 71
imp 756 71
all 757
imp 758 71
imp 759 71
all 760
imp 761 71
imp 762 71
all 763
imp 764 71
imp 765 71
all 766
imp 767 71
imp 716 768
imp 769 71
imp 712 770
imp 771 71
imp 772 352
imp 773 71
imp 774 71
imp 705 775
imp 776 71
imp 777 71
all 778
imp 779 71
imp 780 71
all 781
imp 782 71
imp 783 382
imp 784 71
imp 785 71
imp 127 786
imp 787 71
imp 788 71
all 789
imp 790 71
imp 791 71
all 792
imp 793 71
imp 107 794
all 795
imp 796 71
imp 690 797
imp 798 71
imp 799 71
imp 83 800
imp 801 71
imp 802 71
all 803
imp 804 71
imp 805 71
all 806
imp 807 71
= 256 90
imp 809 71
all 810
imp 811 71
+ 95 112
= 17 813
imp 814 71
all 815
imp 816 71
imp 817 71
imp 812 818
imp 819 71
imp 144 775
imp 821 71
imp 822 71
all 823
imp 824 71
imp 825 71
all 826
imp 827 71
imp 828 382
imp 829 71
imp 830 71
imp 127 831
imp 832 71
imp 833 71
all 834
imp 835 71
imp 836 71
all 837
imp 838 71
imp 107 839
all 840
imp 841 71
imp 820 842
imp 843 71
imp 844 71
imp 83 845
imp 846 71
imp 847 71
all 848
imp 849 71
imp 850 71
all 851
imp 852 71
= 256 409
imp 854 71
all 855
imp 856 71
+ 414 112
= 292 858
imp 859 71
all 860
imp 861 71
imp 862 71
imp 857 863
imp 864 71
* 88 1
+ 110 866
= 5 867
imp 437 868
imp 865 869
imp 853 870
* 85 135
s 872
= 109 873
imp 874 71
all 875
imp 876 71
* 1 873
+ 878 17
= 161 879
imp 880 71
all 881
imp 882 71
imp 883 71
imp 877 884
imp 885 71
imp 886 775
imp 887 71
imp 888 71
all 889
imp 890 71
imp 891 71
all 892
imp 893 71
imp 894 382
imp 895 71
imp 896 71
imp 127 897
imp 898 71
imp 899 71
all 900
imp 901 71
imp 902 71
all 903
imp 904 71
imp 107 905
all 906
imp 907 71
imp 103 908
imp 909 71
imp 910 71
imp 83 911
imp 912 71
imp 913 71
all 914
imp 915 71
imp 916 71
all 917
imp 918 71
* 39 292
s 920
= 109 921
imp 922 71
all 923
imp 924 71
v n7
* 1 921
+ 927 17
= 926 928
imp 929 71
all 930
imp 931 71
imp 932 71
imp 925 933
imp 934 71
* 87 292
s 936
= 7 937
imp 938 71
all 939
imp 940 71
* 1 937
+ 942 5
= 926 943
imp 944 71
all 945
imp 946 71
imp 947 71
imp 941 948
imp 949 71
+ 5 866
= 17 951
imp 950 952
imp 935 953
imp 919 954
all 955
* 85 161
s 957
= 109 958
imp 959 71
all 960
imp 961 71
v n15
* 1 958
+ 964 17
= 963 965
imp 966 71
all 967
imp 968 71
imp 969 71
imp 962 970
imp 971 71
imp 972 775
imp 973 71
imp 974 71
all 975
imp 976 71
imp 977 71
all 978
imp 979 71
imp 980 382
imp 981 71
imp 982 71
imp 127 983
imp 984 71
imp 985 71
all 986
imp 987 71
imp 988 71
all 989
imp 990 71
imp 107 991
all 992
imp 993 71
imp 103 994
imp 995 71
imp 996 71
imp 83 997
imp 998 71
imp 999 71
all 1000
imp 1001 71
imp 1002 71
all 1003
imp 1004 71
* 39 926
s 1006
= 109 1007
imp 1008 71
all 1009
imp 1010 71
* 1 1007
+ 1012 17
= 159 1013
imp 1014 71
all 1015
imp 1016 71
imp 1017 71
imp 1011 1018
imp 1019 71
* 87 926
s 1021
= 7 1022
imp 1023 71
all 1024
imp 1025 71
* 1 1022
+ 1027 5
= 159 1028
imp 1029 71
all 1030
imp 1031 71
imp 1032 71
imp 1026 1033
imp 1034 71
imp 1035 952
imp 1020 1036
imp 1005 1037
all 1038
all 1039
* 85 963
s 1041
= 109 1042
imp 1043 71
all 1044
imp 1045 71
v n16
* 1 1042
+ 1048 17
= 1047 1049
imp 1050 71
all 1051
imp 1052 71
imp 1053 71
imp 1046 1054
imp 1055 71
imp 1056 355
imp 1057 71
imp 1058 71
all 1059
imp 1060 71
imp 1061 71
all 1062
imp 1063 71
imp 1064 382
imp 1065 71
imp 1066 71
imp 127 1067
imp 1068 71
imp 1069 71
all 1070
imp 1071 71
imp 1072 71
all 1073
imp 1074 71
imp 107 1075
all 1076
imp 1077 71
imp 103 1078
imp 1079 71
imp 1080 71
imp 83 1081
imp 1082 71
imp 1083 71
all 1084
imp 1085 71
imp 1086 71
all 1087
imp 1088 71
* 39 159
s 1090
= 109 1091
imp 1092 71
all 1093
imp 1094 71
v n9
* 1 1091
+ 1097 17
= 1096 1098
imp 1099 71
all 1100
imp 1101 71
imp 1102 71
imp 1095 1103
imp 1104 71
* 87 159
s 1106
= 7 1107
imp 1108 71
all 1109
imp 1110 71
* 1 1107
+ 1112 5
= 1096 1113
imp 1114 71
all 1115
imp 1116 71
imp 1117 71
imp 1111 1118
imp 1119 71
imp 1120 440
imp 1105 1121
imp 1089 1122
all 1123
all 1124
all 1125
= 219 137
imp 1127 71
all 1128
imp 1129 71
imp 1130 71
imp 134 1131
imp 1132 71
imp 1133 355
imp 1134 71
imp 1135 71
all 1136
imp 1137 71
imp 1138 71
all 1139
imp 1140 71
imp 1141 382
imp 1142 71
imp 1143 71
imp 127 1144
imp 1145 71
imp 1146 71
all 1147
imp 1148 71
imp 1149 71
all 1150
imp 1151 71
imp 107 1152
all 1153
imp 1154 71
imp 103 1155
imp 1156 71
imp 1157 71
imp 83 1158
imp 1159 71
imp 1160 71
all 1161
imp 1162 71
imp 1163 71
all 1164
imp 1165 71
v n10
= 1167 415
imp 1168 71
all 1169
imp 1170 71
imp 1171 71
imp 413 1172
imp 1173 71
= 1167 430
imp 1175 71
all 1176
imp 1177 71
imp 1178 71
imp 428 1179
imp 1180 71
imp 1181 440
imp 1174 1182
imp 1166 1183
all 1184
all 1185
all 1186
all 1187
mp 449 487 487
spec 448 112 1189
spec 1188 110 1190
spec 1126 88 1191
spec 1040 1 1192
spec 956 17 1193
spec 871 5 1194
mp 808 1195 487
mp 678 1196 487
mp 663 1197 487
subst 451 452 455 648 1198
intro 1199
intro 1200
intro 1201
gen 1202
gen 1203
gen 1204
gen 1205
gen 1206
intro 1207
intro 1208
intro 487
mp 450 1209 1210
intro 1211
* 481 5
= 1213 1
* 1 18
* 5 481
= 1216 1
+ 569 49
* 5 110
* 5 17
+ 1219 1220
= 1221 1
+ 55 49
* 110 5
+ 1224 1220
+ 1224 1
= 1225 1226
spec 51 1 487
spec 50 5 1228
refl 1223
law 1230
subst 1227 49 44 1229 1231
+ 1 1220
= 1221 1233
spec 50 17 1228
refl 1218
law 1236
subst 1234 569 55 1235 1237
subst 1222 1223 62 1232 1238
* 5 484
+ 1219 44
= 1240 1241
spec 59 1 487
spec 58 17 1243
spec 1242 5 1244
subst 1217 1218 62 1239 1245
* 481 1
* 1 481
= 1247 1248
spec 51 18 487
spec 1249 1 1250
subst 1214 1215 62 1246 1251
gen 1252
gen 1253
gen 1254
mp 66 1212 1255
intro 1256
+ 5 588
* 17 1258
* 17 588
+ 54 1260
= 1259 1261
imp 57 1262
all 1263
+ 1 0
* 5 1265
* 5 0
+ 44 1267
= 1266 1268
ind 57
+ 5 0
* 17 1271
= 1272 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1276 1277
* 17 0
= 1 1279
mul0 5
law 1281
refl 1267
law 1283
subst 1280 1267 0 1282 1284
refl 1275
law 1286
subst 1278 0 1267 1285 1287
= 1 1276
add0 44
law 1290
subst 1289 1275 44 1291 1287
subst 1274 1275 1268 1288 1292
= 1272 55
add0 1
law 1295
refl 1266
law 1297
subst 1294 1265 1 1296 1298
subst 1273 44 1268 1293 1299
mp 1269 1270 1300
+ 17 6
* 110 1302
= 1303 1
* 17 9
* 110 364
= 1306 1
+ 53 17
* 110 18
+ 1309 110
= 1310 1
+ 56 17
* 110 17
+ 1313 1224
+ 1314 110
= 1315 1
+ 55 17
+ 54 1317
+ 1224 110
+ 1313 1319
+ 1313 1
= 1320 1321
* 110 6
= 1 1323
mulS 17 1
law 1325
refl 1260
law 1327
subst 1324 1260 1317 1326 1328
refl 1318
law 1330
subst 1322 1317 1260 1329 1331
+ 1314 1
+ 1313 1226
= 1333 1334
* 112 110
+ 1336 5
+ 1337 1
+ 1336 8
= 1338 1339
all 1340
spec 23 54 487
spec 1341 55 1342
spec 1335 17 1343
subst 1316 1318 1261 1332 1344
= 1310 485
refl 1308
law 1347
subst 1346 53 56 487 1348
subst 1311 1312 1261 1345 1349
mulS 17 8
law 1351
subst 1307 1308 1261 1350 1352
= 1303 438
addS 5 1
law 1355
refl 1259
law 1357
subst 1354 1258 9 1356 1358
subst 1304 1305 1261 1353 1359
intro 1360
gen 1361
mp 1264 1301 1362
gen 1363
gen 1364
mp 60 1257 1365
intro 1366
* 5 588
* 588 5
= 1368 1369
imp 50 1370
all 1371
* 1 0
= 1373 36
ind 50
= 1267 1
* 0 5
= 1 1377
spec 37 1 487
refl 36
law 1380
subst 1378 36 0 1379 1381
mul0 1
law 1383
subst 1376 0 36 1382 1384
mp 1374 1375 1385
* 17 6
= 1387 1
+ 44 5
+ 54 17
= 1390 1
+ 49 5
* 6 17
= 1 1393
spec 47 1 487
spec 46 5 1395
refl 1369
law 1397
subst 1394 1369 1392 1396 1398
+ 1 17
= 1390 1400
refl 1389
law 1402
subst 1401 44 49 487 1403
subst 1391 1392 1369 1399 1404
mulS 5 1
law 1406
subst 1388 1389 1369 1405 1407
intro 1408
gen 1409
mp 1372 1386 1410
gen 1411
mp 52 1367 1412
intro 1413
* 6 588
+ 1368 588
= 1415 1416
imp 46 1417
all 1418
* 588 0
+ 1373 0
= 1420 1421
ind 46
* 6 0
= 1424 1
= 0 1
+ 1267 0
= 1 1427
add0 1373
law 1429
refl 1421
law 1431
subst 1428 1421 1373 1430 1432
= 1 1267
refl 1373
law 1435
subst 1434 1373 0 1384 1436
subst 1426 1373 1421 1433 1437
mul0 588
law 1439
subst 1425 0 1421 1438 1440
mp 1422 1423 1441
* 108 6
= 1443 1
+ 43 6
+ 196 108
= 1446 1
+ 45 6
+ 54 5
+ 1449 108
= 1450 1
+ 45 5
s 1452
+ 1449 17
s 1454
= 1455 1
+ 1389 1
s 1457
+ 1390 5
s 1459
= 1460 1
+ 1389 588
+ 1390 6
+ 1 6
= 1463 1464
= 1 1387
refl 1368
law 1467
subst 1466 1368 1389 1407 1468
refl 1462
law 1470
subst 1465 1389 1368 1469 1471
= 1 1463
addS 1389 1
law 1474
subst 1473 1462 1458 1475 1471
subst 1461 1462 1416 1472 1476
= 1455 588
+ 1449 1
+ 1277 5
= 1479 1480
+ 1313 5
+ 1482 1
+ 1321 5
= 1483 1484
all 1485
spec 29 44 487
spec 1486 1 1487
spec 1481 5 1488
refl 1453
law 1490
subst 1478 1452 1457 1489 1491
subst 1456 1458 1416 1477 1492
addS 45 5
law 1494
subst 1451 1453 1416 1493 1495
+ 1 108
= 1446 1497
refl 1445
law 1499
subst 1498 43 45 487 1500
subst 1447 1448 1416 1496 1501
mulS 6 1
law 1503
subst 1444 1445 1416 1502 1504
intro 1505
gen 1506
mp 1419 1442 1507
gen 1508
mp 48 1414 1509
intro 1510
* 39 588
= 1512 588
imp 41 1513
all 1514
* 39 0
= 1516 0
ind 41
mul0 39
law 1519
mp 1517 1518 1520
* 39 6
= 1522 1
+ 40 39
+ 68 39
= 1525 1
+ 40 0
s 1527
+ 68 0
s 1529
= 1530 1
s 40
= 69 588
refl 1532
law 1534
subst 1533 40 1 487 1535
= 1530 588
add0 40
law 1538
refl 1528
law 1540
subst 1537 1527 40 1539 1541
subst 1531 1532 588 1536 1542
addS 40 0
law 1544
subst 1526 1528 588 1543 1545
mulS 39 1
law 1547
subst 1523 1524 588 1546 1548
intro 1549
gen 1550
mp 1515 1521 1551
mp 42 1511 1552
intro 1553
* 0 588
= 1555 0
imp 37 1556
all 1557
* 0 0
= 1559 0
ind 37
mul0 0
law 1562
mp 1560 1561 1563
* 0 6
= 1565 1
+ 36 0
+ 1377 0
= 1568 1
add0 36
law 1570
subst 1569 36 0 487 1571
mulS 0 1
law 1573
subst 1566 1567 0 1572 1574
intro 1575
gen 1576
mp 1558 1564 1577
mp 38 1554 1578
intro 1579
+ 110 18
= 1581 1
+ 481 5
= 1583 1
+ 459 1
+ 17 110
+ 1586 1
= 1587 494
+ 110 5
+ 1589 1
+ 110 8
= 1590 1591
all 1592
spec 23 5 487
spec 1593 17 1594
spec 1588 1 1595
= 1583 13
refl 19
law 1598
subst 1597 18 459 489 1599
subst 1584 1585 31 1596 1600
= 1 1583
+ 481 1
= 1603 493
+ 112 5
+ 1605 1
= 1606 496
all 1607
spec 23 17 487
spec 1608 5 1609
spec 1604 1 1610
subst 1602 19 20 1611 1599
subst 1582 19 31 1601 1612
gen 1613
gen 1614
gen 1615
mp 35 1580 1616
intro 1617
+ 17 13
+ 1589 17
= 1 1620
spec 1608 1 1609
spec 1592 5 1622
refl 26
law 1624
subst 1621 26 1619 1623 1625
= 1581 484
= 25 1400
spec 15 5 487
spec 1628 1 1629
refl 20
law 1631
subst 1627 8 13 1630 1632
subst 1582 1619 26 1626 1633
subst 1584 20 26 1634 1611
gen 1635
gen 1636
gen 1637
mp 30 1618 1638
intro 1639
+ 18 588
+ 17 1258
= 1641 1642
imp 21 1643
all 1644
+ 8 0
+ 5 1265
= 1646 1647
ind 21
+ 18 0
= 1650 1
= 18 25
= 1 1271
refl 1265
law 1654
subst 1653 1265 1 1296 1655
refl 8
law 1657
subst 1652 1 1265 1656 1658
add0 8
law 1660
subst 1651 8 1647 1659 1661
mp 1648 1649 1662
+ 481 6
= 1664 1
s 19
s 1583
= 1667 1
s 20
s 1581
= 1670 1
+ 17 9
+ 110 364
= 1673 484
= 1 1302
refl 1258
law 1676
subst 1675 1258 9 1356 1677
refl 1672
law 1679
subst 1674 9 1258 1678 1680
= 1 1673
addS 17 8
law 1683
subst 1682 1672 1669 1684 1680
subst 1671 1672 1642 1681 1685
= 1667 588
refl 1666
law 1688
subst 1687 19 20 487 1689
subst 1668 1669 1642 1686 1690
addS 18 1
law 1692
subst 1665 1666 1642 1691 1693
intro 1694
gen 1695
mp 1645 1663 1696
gen 1697
gen 1698
mp 24 1640 1699
intro 1700
+ 588 5
= 1258 1702
imp 14 1703
all 1704
= 1265 2
ind 14
= 1271 1
+ 0 5
= 1 1709
spec 3 1 487
refl 2
law 1712
subst 1710 2 1 1711 1713
subst 1708 1 2 1714 1296
mp 1706 1707 1715
= 1302 1
= 364 1
s 13
+ 6 17
= 1 1720
spec 11 1 487
spec 10 5 1722
refl 1702
law 1724
subst 1721 1702 1719 1723 1725
= 364 588
refl 9
law 1728
subst 1727 8 13 487 1729
subst 1718 1719 1702 1726 1730
subst 1717 9 1702 1731 1356
intro 1732
gen 1733
mp 1705 1716 1734
gen 1735
mp 16 1701 1736
intro 1737
+ 6 588
s 1258
= 1739 1740
imp 10 1741
all 1742
+ 588 0
s 1265
= 1744 1745
ind 10
+ 6 0
= 1748 1
= 6 588
refl 588
law 1751
subst 1750 1 1265 1656 1752
add0 588
law 1754
subst 1749 588 1745 1753 1755
mp 1746 1747 1756
+ 108 6
= 1758 1
s 7
+ 108 5
s 1761
= 1762 1
s 9
s 364
= 1765 588
refl 1764
law 1767
subst 1766 9 1258 1678 1768
= 1762 588
refl 1760
law 1771
subst 1770 7 9 487 1772
subst 1763 1764 1740 1769 1773
addS 6 1
law 1775
subst 1759 1760 1740 1774 1776
intro 1777
gen 1778
mp 1743 1757 1779
gen 1780
mp 12 1738 1781
intro 1782
+ 0 588
= 1784 588
imp 3 1785
all 1786
+ 0 0
= 1788 0
ind 3
add0 0
law 1791
mp 1789 1790 1792
+ 0 6
= 1794 1
s 2
s 1709
= 1797 588
refl 1796
law 1799
subst 1798 2 1 487 1800
addS 0 1
law 1802
subst 1795 1796 588 1801 1803
intro 1804
gen 1805
mp 1787 1793 1806
mp 4 1783 1807"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FaulFixedRow3Prefix2Linked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = (n4 + (n2 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0)))) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)))) → (n3 = (n4 + (n2 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))))))))))) :=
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
end FaulFixedRow3Prefix2Linked
