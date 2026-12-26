import Replay

namespace PellPowerGraphLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
s 254
* 255 14
s 256
= 46 257
imp 258 18
all 259
imp 260 18
* 12 257
+ 262 44
= 22 263
imp 264 18
all 265
imp 266 18
imp 267 18
imp 261 268
imp 269 18
v n10
s 271
= 60 272
imp 273 18
all 274
imp 275 18
* 101 137
+ 277 145
v n23
+ 168 138
* 279 280
+ 160 132
* 130 282
+ 281 283
+ 278 284
+ 285 22
* 32 137
+ 287 126
* 130 280
* 279 282
+ 289 290
+ 288 291
+ 292 38
= 286 293
+ 146 164
* 33 137
+ 296 167
+ 295 297
+ 298 12
+ 128 156
* 37 137
+ 301 159
+ 300 302
+ 303 14
= 299 304
imp 305 18
imp 155 306
imp 307 18
imp 308 18
imp 294 309
imp 310 18
imp 311 18
imp 124 312
imp 313 18
imp 314 18
imp 122 315
imp 316 18
imp 317 18
imp 111 318
imp 319 18
imp 320 18
all 321
imp 322 18
imp 323 18
all 324
imp 325 18
imp 326 18
all 327
imp 328 18
imp 329 18
all 330
imp 331 18
imp 332 18
all 333
imp 334 18
imp 335 18
all 336
imp 337 18
imp 338 18
all 339
imp 340 18
imp 341 18
all 342
imp 343 18
imp 99 344
imp 81 345
imp 276 346
all 347
all 348
all 349
imp 350 18
imp 270 351
imp 352 18
imp 353 18
imp 31 354
imp 355 18
imp 356 18
all 357
imp 358 18
imp 359 18
all 360
imp 361 18
v n11
s 363
* 364 14
s 365
= 46 366
imp 367 18
all 368
imp 369 18
* 12 366
+ 371 44
= 22 372
imp 373 18
all 374
imp 375 18
imp 376 18
imp 370 377
imp 378 18
v n14
= 60 380
imp 381 18
all 382
imp 383 18
v n25
* 101 385
v n24
* 32 387
+ 386 388
v n27
* 33 279
* 37 130
+ 391 392
* 390 393
v n26
* 37 279
* 33 130
+ 396 397
* 395 398
+ 394 399
+ 389 400
+ 401 22
* 32 385
* 101 387
+ 403 404
* 395 393
* 390 398
+ 406 407
+ 405 408
+ 409 38
= 402 410
* 101 279
* 32 130
+ 412 413
* 33 385
* 37 387
+ 415 416
+ 414 417
+ 418 12
* 32 279
* 101 130
+ 420 421
* 37 385
* 33 387
+ 423 424
+ 422 425
+ 426 14
= 419 427
imp 428 18
imp 155 429
imp 430 18
imp 431 18
imp 411 432
imp 433 18
imp 434 18
imp 124 435
imp 436 18
imp 437 18
imp 122 438
imp 439 18
imp 440 18
imp 111 441
imp 442 18
imp 443 18
all 444
imp 445 18
imp 446 18
all 447
imp 448 18
imp 449 18
all 450
imp 451 18
imp 452 18
all 453
imp 454 18
imp 455 18
all 456
imp 457 18
imp 458 18
all 459
imp 460 18
imp 461 18
all 462
imp 463 18
imp 464 18
all 465
imp 466 18
imp 99 467
imp 81 468
imp 384 469
all 470
all 471
all 472
imp 473 18
imp 379 474
imp 475 18
imp 476 18
imp 31 477
imp 478 18
imp 479 18
all 480
imp 481 18
imp 482 18
all 483
imp 484 18
* 101 32
= 486 0
v n12
* 38 488
* 22 363
+ 489 490
* 14 271
* 12 100
+ 492 493
* 380 494
v n13
* 12 271
* 14 100
+ 497 498
* 496 499
+ 495 500
+ 491 501
+ 502 32
* 22 488
* 38 363
+ 504 505
* 496 494
* 380 499
+ 507 508
+ 506 509
+ 510 101
= 503 511
* 33 37
= 513 0
* 38 271
* 22 100
+ 515 516
* 14 488
* 12 363
+ 518 519
+ 517 520
+ 521 37
* 22 271
* 38 100
+ 523 524
* 12 488
* 14 363
+ 526 527
+ 525 528
+ 529 33
= 522 530
imp 531 18
imp 514 532
imp 533 18
imp 534 18
imp 512 535
imp 536 18
imp 537 18
imp 487 538
imp 539 18
imp 540 18
imp 485 541
imp 542 18
imp 543 18
all 544
imp 545 18
imp 546 18
all 547
imp 548 18
imp 549 18
all 550
imp 551 18
imp 552 18
all 553
imp 554 18
imp 362 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
+ 271 100
* 568 568
+ 569 271
+ 112 101
* 571 571
+ 572 112
+ 570 573
* 574 574
+ 575 570
s 576
+ 577 12
= 578 366
imp 579 18
all 580
imp 581 18
+ 371 576
= 22 583
imp 584 18
all 585
imp 586 18
imp 587 18
imp 582 588
imp 589 18
imp 590 474
imp 591 18
imp 592 18
imp 31 593
imp 594 18
imp 595 18
all 596
imp 597 18
imp 598 18
all 599
imp 600 18
* 101 488
* 32 363
+ 602 603
* 33 271
* 37 100
+ 605 606
* 380 607
* 37 271
* 33 100
+ 609 610
* 496 611
+ 608 612
+ 604 613
+ 614 22
* 32 488
* 101 363
+ 616 617
* 496 607
* 380 611
+ 619 620
+ 618 621
+ 622 38
= 615 623
* 101 271
* 32 100
+ 625 626
* 33 488
* 37 363
+ 628 629
+ 627 630
+ 631 12
* 32 271
* 101 100
+ 633 634
* 37 488
* 33 363
+ 636 637
+ 635 638
+ 639 14
= 632 640
imp 641 18
imp 155 642
imp 643 18
imp 644 18
imp 624 645
imp 646 18
imp 647 18
imp 124 648
imp 649 18
s 364
* 651 14
s 652
= 46 653
imp 654 18
all 655
imp 656 18
* 12 653
+ 658 44
= 22 659
imp 660 18
all 661
imp 662 18
imp 663 18
imp 657 664
imp 665 18
s 380
= 60 667
imp 668 18
all 669
imp 670 18
imp 671 469
all 672
all 673
all 674
imp 675 18
imp 666 676
imp 677 18
imp 678 18
imp 31 679
imp 680 18
imp 681 18
all 682
imp 683 18
imp 684 18
all 685
imp 686 18
imp 650 687
imp 601 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
imp 704 18
imp 567 705
imp 706 18
imp 707 18
imp 253 708
imp 709 18
* 254 14
s 711
= 46 712
imp 713 18
all 714
imp 715 18
* 12 712
+ 717 44
= 22 718
imp 719 18
all 720
imp 721 18
imp 722 18
imp 716 723
imp 724 18
= 60 271
imp 726 18
all 727
imp 728 18
imp 729 346
all 730
all 731
all 732
imp 733 18
imp 725 734
imp 735 18
imp 736 18
imp 31 737
imp 738 18
imp 739 18
all 740
imp 741 18
imp 742 18
all 743
imp 744 18
imp 745 18
all 746
imp 747 18
imp 748 18
all 749
imp 750 18
imp 751 18
all 752
imp 753 18
imp 754 18
all 755
imp 756 18
all 757
all 758
all 759
all 760
all 761
all 762
all 763
= 101 38
= 32 22
= 33 14
= 37 12
imp 768 18
imp 767 769
imp 770 18
imp 771 18
imp 766 772
imp 773 18
imp 774 18
imp 765 775
imp 776 18
imp 485 777
imp 601 778
all 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
all 788
all 789
all 790
all 791
all 792
all 793
imp 687 650
imp 601 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
imp 811 18
imp 794 812
imp 813 18
imp 814 18
imp 764 815
imp 816 18
imp 817 18
imp 704 818
imp 819 18
imp 820 18
imp 567 821
imp 822 18
imp 823 18
imp 253 824
imp 825 18
imp 811 826
imp 794 827
imp 764 828
imp 710 829"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
s 0
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
s 254
* 255 14
s 256
= 46 257
imp 258 18
all 259
imp 260 18
* 12 257
+ 262 44
= 22 263
imp 264 18
all 265
imp 266 18
imp 267 18
imp 261 268
imp 269 18
v n10
s 271
= 60 272
imp 273 18
all 274
imp 275 18
* 101 137
+ 277 145
v n23
+ 168 138
* 279 280
+ 160 132
* 130 282
+ 281 283
+ 278 284
+ 285 22
* 32 137
+ 287 126
* 130 280
* 279 282
+ 289 290
+ 288 291
+ 292 38
= 286 293
+ 146 164
* 33 137
+ 296 167
+ 295 297
+ 298 12
+ 128 156
* 37 137
+ 301 159
+ 300 302
+ 303 14
= 299 304
imp 305 18
imp 155 306
imp 307 18
imp 308 18
imp 294 309
imp 310 18
imp 311 18
imp 124 312
imp 313 18
imp 314 18
imp 122 315
imp 316 18
imp 317 18
imp 111 318
imp 319 18
imp 320 18
all 321
imp 322 18
imp 323 18
all 324
imp 325 18
imp 326 18
all 327
imp 328 18
imp 329 18
all 330
imp 331 18
imp 332 18
all 333
imp 334 18
imp 335 18
all 336
imp 337 18
imp 338 18
all 339
imp 340 18
imp 341 18
all 342
imp 343 18
imp 99 344
imp 81 345
imp 276 346
all 347
all 348
all 349
imp 350 18
imp 270 351
imp 352 18
imp 353 18
imp 31 354
imp 355 18
imp 356 18
all 357
imp 358 18
imp 359 18
all 360
imp 361 18
v n11
s 363
* 364 14
s 365
= 46 366
imp 367 18
all 368
imp 369 18
* 12 366
+ 371 44
= 22 372
imp 373 18
all 374
imp 375 18
imp 376 18
imp 370 377
imp 378 18
v n14
= 60 380
imp 381 18
all 382
imp 383 18
v n25
* 101 385
v n24
* 32 387
+ 386 388
v n27
* 33 279
* 37 130
+ 391 392
* 390 393
v n26
* 37 279
* 33 130
+ 396 397
* 395 398
+ 394 399
+ 389 400
+ 401 22
* 32 385
* 101 387
+ 403 404
* 395 393
* 390 398
+ 406 407
+ 405 408
+ 409 38
= 402 410
* 101 279
* 32 130
+ 412 413
* 33 385
* 37 387
+ 415 416
+ 414 417
+ 418 12
* 32 279
* 101 130
+ 420 421
* 37 385
* 33 387
+ 423 424
+ 422 425
+ 426 14
= 419 427
imp 428 18
imp 155 429
imp 430 18
imp 431 18
imp 411 432
imp 433 18
imp 434 18
imp 124 435
imp 436 18
imp 437 18
imp 122 438
imp 439 18
imp 440 18
imp 111 441
imp 442 18
imp 443 18
all 444
imp 445 18
imp 446 18
all 447
imp 448 18
imp 449 18
all 450
imp 451 18
imp 452 18
all 453
imp 454 18
imp 455 18
all 456
imp 457 18
imp 458 18
all 459
imp 460 18
imp 461 18
all 462
imp 463 18
imp 464 18
all 465
imp 466 18
imp 99 467
imp 81 468
imp 384 469
all 470
all 471
all 472
imp 473 18
imp 379 474
imp 475 18
imp 476 18
imp 31 477
imp 478 18
imp 479 18
all 480
imp 481 18
imp 482 18
all 483
imp 484 18
* 101 32
= 486 0
v n12
* 38 488
* 22 363
+ 489 490
* 14 271
* 12 100
+ 492 493
* 380 494
v n13
* 12 271
* 14 100
+ 497 498
* 496 499
+ 495 500
+ 491 501
+ 502 32
* 22 488
* 38 363
+ 504 505
* 496 494
* 380 499
+ 507 508
+ 506 509
+ 510 101
= 503 511
* 33 37
= 513 0
* 38 271
* 22 100
+ 515 516
* 14 488
* 12 363
+ 518 519
+ 517 520
+ 521 37
* 22 271
* 38 100
+ 523 524
* 12 488
* 14 363
+ 526 527
+ 525 528
+ 529 33
= 522 530
imp 531 18
imp 514 532
imp 533 18
imp 534 18
imp 512 535
imp 536 18
imp 537 18
imp 487 538
imp 539 18
imp 540 18
imp 485 541
imp 542 18
imp 543 18
all 544
imp 545 18
imp 546 18
all 547
imp 548 18
imp 549 18
all 550
imp 551 18
imp 552 18
all 553
imp 554 18
imp 362 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
+ 271 100
* 568 568
+ 569 271
+ 112 101
* 571 571
+ 572 112
+ 570 573
* 574 574
+ 575 570
s 576
+ 577 12
= 578 366
imp 579 18
all 580
imp 581 18
+ 371 576
= 22 583
imp 584 18
all 585
imp 586 18
imp 587 18
imp 582 588
imp 589 18
imp 590 474
imp 591 18
imp 592 18
imp 31 593
imp 594 18
imp 595 18
all 596
imp 597 18
imp 598 18
all 599
imp 600 18
* 101 488
* 32 363
+ 602 603
* 33 271
* 37 100
+ 605 606
* 380 607
* 37 271
* 33 100
+ 609 610
* 496 611
+ 608 612
+ 604 613
+ 614 22
* 32 488
* 101 363
+ 616 617
* 496 607
* 380 611
+ 619 620
+ 618 621
+ 622 38
= 615 623
* 101 271
* 32 100
+ 625 626
* 33 488
* 37 363
+ 628 629
+ 627 630
+ 631 12
* 32 271
* 101 100
+ 633 634
* 37 488
* 33 363
+ 636 637
+ 635 638
+ 639 14
= 632 640
imp 641 18
imp 155 642
imp 643 18
imp 644 18
imp 624 645
imp 646 18
imp 647 18
imp 124 648
imp 649 18
s 364
* 651 14
s 652
= 46 653
imp 654 18
all 655
imp 656 18
* 12 653
+ 658 44
= 22 659
imp 660 18
all 661
imp 662 18
imp 663 18
imp 657 664
imp 665 18
s 380
= 60 667
imp 668 18
all 669
imp 670 18
imp 671 469
all 672
all 673
all 674
imp 675 18
imp 666 676
imp 677 18
imp 678 18
imp 31 679
imp 680 18
imp 681 18
all 682
imp 683 18
imp 684 18
all 685
imp 686 18
imp 650 687
imp 601 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
imp 704 18
imp 567 705
imp 706 18
imp 707 18
imp 253 708
imp 709 18
imp 710 253
imp 710 567
imp 710 704
* 254 14
s 714
= 46 715
imp 716 18
all 717
imp 718 18
* 12 715
+ 720 44
= 22 721
imp 722 18
all 723
imp 724 18
imp 725 18
imp 719 726
imp 727 18
= 60 271
imp 729 18
all 730
imp 731 18
imp 732 346
all 733
all 734
all 735
imp 736 18
imp 728 737
imp 738 18
imp 739 18
imp 31 740
imp 741 18
imp 742 18
all 743
imp 744 18
imp 745 18
all 746
imp 747 18
imp 748 18
all 749
imp 750 18
imp 751 18
all 752
imp 753 18
imp 754 18
all 755
imp 756 18
imp 757 18
all 758
imp 759 18
all 760
all 761
all 762
all 763
all 764
all 765
all 766
imp 767 767
= 101 38
= 32 22
= 33 14
= 37 12
imp 772 18
imp 771 773
imp 774 18
imp 775 18
imp 770 776
imp 777 18
imp 778 18
imp 769 779
imp 780 18
imp 485 781
imp 601 782
all 783
all 784
all 785
all 786
all 787
all 788
all 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
imp 798 798
imp 687 650
imp 601 800
all 801
all 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
imp 816 816
imp 816 18
imp 798 818
imp 819 18
imp 820 18
imp 767 821
imp 822 18
imp 823 18
imp 704 824
imp 825 18
imp 826 18
imp 567 827
imp 828 18
hyp
mp 710 830 830
mp 253 830 831
mp 567 830 831
mp 704 830 831
mp 767 830 830
mp 767 830 835
mp 798 830 830
mp 798 830 837
mp 816 830 830
mp 816 838 839
intro 840
mp 820 836 841
intro 842
mp 823 834 843
intro 844
mp 826 833 845
intro 846
mp 829 832 847
intro 848
intro 849
intro 850
intro 851
intro 852
intro 853
intro 830
mp 817 854 855
intro 856
mp 799 857 855
intro 858
mp 768 859 855
intro 860
mp 707 830 830
intro 862
intro 863
mp 709 830 864
intro 865
dne 866
mp 704 830 830
intro 868
intro 869
mp 706 867 870
intro 871
dne 872
intro 873
mp 713 861 874
intro 875
mp 567 830 830
intro 877
intro 878
mp 706 867 879
intro 880
dne 881
intro 882
mp 712 876 883
intro 884
mp 253 830 830
intro 886
intro 887
mp 709 830 888
intro 889
dne 890
intro 891
mp 711 885 892"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellPowerGraphLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
end PellPowerGraphLinked
