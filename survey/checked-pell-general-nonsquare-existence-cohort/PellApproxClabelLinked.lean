import Replay

namespace PellApproxClabelLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
v n5
* 8 9
+ 10 6
= 3 11
bot
imp 12 13
all 14
imp 15 13
v n3
s 17
+ 18 2
= 19 11
imp 20 13
all 21
imp 22 13
v n2
s 24
+ 25 2
= 26 11
imp 27 13
all 28
imp 29 13
v n1
s 31
+ 32 2
= 33 11
imp 34 13
all 35
imp 36 13
* 11 0
+ 38 17
* 11 39
+ 40 24
* 11 41
+ 42 31
s 43
+ 44 2
* 11 11
* 11 46
* 11 47
= 45 48
imp 49 13
all 50
imp 51 13
imp 37 52
imp 30 53
imp 23 54
imp 16 55
all 56
all 57
all 58
all 59
all 60
+ 6 2
* 5 31
s 63
= 62 64
imp 65 13
all 66
imp 67 13
* 2 64
+ 69 5
= 24 70
imp 71 13
all 72
imp 73 13
imp 74 13
imp 68 75
imp 76 13
v n17
= 26 78
imp 79 13
all 80
imp 81 13
* 25 17
s 83
= 33 84
imp 85 13
all 86
imp 87 13
* 2 84
+ 89 31
= 0 90
imp 91 13
all 92
imp 93 13
imp 94 13
imp 88 95
imp 96 13
* 31 7
s 98
+ 99 2
s 25
* 101 17
s 102
= 100 103
imp 104 13
all 105
imp 106 13
* 2 103
+ 108 98
= 0 109
imp 110 13
all 111
imp 112 13
imp 113 13
imp 107 114
imp 115 13
imp 97 116
imp 82 117
all 118
all 119
v n15
s 121
* 122 31
s 123
= 19 124
imp 125 13
all 126
imp 127 13
* 2 124
+ 129 17
= 24 130
imp 131 13
all 132
imp 133 13
imp 134 13
imp 128 135
imp 136 13
imp 137 13
imp 120 138
imp 139 13
imp 140 13
imp 77 141
imp 142 13
imp 143 13
all 144
imp 145 13
imp 146 13
all 147
imp 148 13
= 26 9
imp 150 13
all 151
imp 152 13
v n18
* 8 154
s 8
+ 155 156
* 31 157
s 158
+ 159 2
= 160 103
imp 161 13
all 162
imp 163 13
+ 108 158
= 0 165
imp 166 13
all 167
imp 168 13
imp 169 13
imp 164 170
imp 171 13
imp 97 172
imp 153 173
all 174
all 175
v n13
s 177
+ 178 2
* 18 31
s 180
= 179 181
imp 182 13
all 183
imp 184 13
* 2 181
+ 186 177
= 24 187
imp 188 13
all 189
imp 190 13
imp 191 13
imp 185 192
imp 193 13
imp 194 13
imp 176 195
imp 196 13
imp 197 13
imp 77 198
imp 199 13
imp 200 13
all 201
imp 202 13
imp 203 13
all 204
imp 205 13
imp 206 13
imp 149 207
imp 208 13
imp 209 13
all 210
imp 211 13
s 78
= 26 213
imp 214 13
all 215
imp 216 13
imp 217 117
all 218
all 219
s 122
* 221 31
s 222
= 19 223
imp 224 13
all 225
imp 226 13
* 2 223
+ 228 17
= 24 229
imp 230 13
all 231
imp 232 13
imp 233 13
imp 227 234
imp 235 13
imp 236 13
imp 220 237
imp 238 13
imp 239 13
imp 77 240
imp 241 13
imp 242 13
all 243
imp 244 13
imp 245 13
all 246
imp 247 13
v n12
s 249
+ 250 2
= 251 181
imp 252 13
all 253
imp 254 13
+ 186 249
= 24 256
imp 257 13
all 258
imp 259 13
imp 260 13
imp 255 261
imp 262 13
imp 263 13
imp 176 264
imp 265 13
imp 266 13
imp 77 267
imp 268 13
imp 269 13
all 270
imp 271 13
imp 272 13
all 273
imp 274 13
imp 275 13
imp 248 276
imp 277 13
imp 278 13
all 279
imp 280 13
v n10
s 282
+ 283 2
v n7
= 284 285
imp 286 13
all 287
imp 288 13
+ 285 2
v n9
= 290 291
imp 292 13
all 293
imp 294 13
v n8
+ 296 2
* 177 285
= 297 298
imp 299 13
all 300
imp 301 13
* 9 0
= 303 4
* 285 285
+ 305 0
v n6
* 307 307
* 249 308
+ 309 9
= 306 310
+ 5 2
+ 307 9
= 312 313
imp 314 13
all 315
imp 316 13
s 313
+ 318 2
* 8 177
+ 320 6
= 319 321
imp 322 13
all 323
imp 324 13
imp 325 13
imp 317 326
imp 327 13
imp 328 13
imp 311 329
imp 330 13
imp 331 13
imp 304 332
imp 333 13
= 3 313
imp 335 13
all 336
imp 337 13
+ 9 0
* 339 31
+ 340 17
= 341 285
imp 342 13
imp 338 343
imp 344 13
= 19 313
imp 346 13
all 347
imp 348 13
* 339 2
+ 350 24
= 351 307
imp 352 13
imp 349 353
imp 354 13
s 307
+ 356 2
= 357 321
imp 358 13
all 359
imp 360 13
s 9
+ 362 2
= 363 321
imp 364 13
all 365
imp 366 13
= 3 321
imp 368 13
all 369
imp 370 13
= 19 321
imp 372 13
all 373
imp 374 13
* 8 249
+ 376 6
* 377 9
+ 378 0
* 377 379
+ 380 17
* 377 381
+ 382 24
= 282 383
imp 384 13
imp 375 385
imp 386 13
imp 387 13
imp 371 388
imp 389 13
imp 390 13
imp 367 391
imp 392 13
imp 393 13
imp 361 394
imp 395 13
imp 396 13
imp 355 397
imp 398 13
imp 399 13
imp 345 400
imp 401 13
imp 402 13
imp 334 403
imp 404 13
imp 405 13
imp 302 406
imp 407 13
imp 408 13
imp 295 409
imp 410 13
imp 411 13
imp 289 412
imp 413 13
imp 414 13
imp 281 415
imp 416 13
imp 417 13
imp 212 418
imp 419 13
imp 420 13
all 421
imp 422 13
imp 423 13
all 424
imp 425 13
imp 426 13
all 427
imp 428 13
imp 429 13
all 430
imp 431 13
imp 432 13
all 433
imp 434 13
imp 435 13
all 436
imp 437 13
imp 438 13
all 439
imp 440 13
imp 441 13
all 442
imp 443 13
imp 444 13
all 445
imp 446 13
imp 447 13
all 448
imp 449 13
* 8 17
+ 451 6
* 452 452
* 452 453
* 452 454
= 33 455
imp 456 13
all 457
imp 458 13
imp 450 459
all 460
all 461
all 462
imp 61 463"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
v n5
* 8 9
+ 10 6
= 3 11
bot
imp 12 13
all 14
imp 15 13
v n3
s 17
+ 18 2
= 19 11
imp 20 13
all 21
imp 22 13
v n2
s 24
+ 25 2
= 26 11
imp 27 13
all 28
imp 29 13
v n1
s 31
+ 32 2
= 33 11
imp 34 13
all 35
imp 36 13
* 11 0
+ 38 17
* 11 39
+ 40 24
* 11 41
+ 42 31
s 43
+ 44 2
* 11 11
* 11 46
* 11 47
= 45 48
imp 49 13
all 50
imp 51 13
imp 37 52
imp 30 53
imp 23 54
imp 16 55
all 56
all 57
all 58
all 59
all 60
imp 61 61
+ 6 2
* 5 31
s 64
= 63 65
imp 66 13
all 67
imp 68 13
* 2 65
+ 70 5
= 24 71
imp 72 13
all 73
imp 74 13
imp 75 13
imp 69 76
imp 77 13
v n17
= 26 79
imp 80 13
all 81
imp 82 13
* 25 17
s 84
= 33 85
imp 86 13
all 87
imp 88 13
* 2 85
+ 90 31
= 0 91
imp 92 13
all 93
imp 94 13
imp 95 13
imp 89 96
imp 97 13
* 31 7
s 99
+ 100 2
s 25
* 102 17
s 103
= 101 104
imp 105 13
all 106
imp 107 13
* 2 104
+ 109 99
= 0 110
imp 111 13
all 112
imp 113 13
imp 114 13
imp 108 115
imp 116 13
imp 98 117
imp 83 118
all 119
all 120
v n15
s 122
* 123 31
s 124
= 19 125
imp 126 13
all 127
imp 128 13
* 2 125
+ 130 17
= 24 131
imp 132 13
all 133
imp 134 13
imp 135 13
imp 129 136
imp 137 13
imp 138 13
imp 121 139
imp 140 13
imp 141 13
imp 78 142
imp 143 13
imp 144 13
all 145
imp 146 13
imp 147 13
all 148
imp 149 13
= 26 9
imp 151 13
all 152
imp 153 13
v n18
* 8 155
s 8
+ 156 157
* 31 158
s 159
+ 160 2
= 161 104
imp 162 13
all 163
imp 164 13
+ 109 159
= 0 166
imp 167 13
all 168
imp 169 13
imp 170 13
imp 165 171
imp 172 13
imp 98 173
imp 154 174
all 175
all 176
v n13
s 178
+ 179 2
* 18 31
s 181
= 180 182
imp 183 13
all 184
imp 185 13
* 2 182
+ 187 178
= 24 188
imp 189 13
all 190
imp 191 13
imp 192 13
imp 186 193
imp 194 13
imp 195 13
imp 177 196
imp 197 13
imp 198 13
imp 78 199
imp 200 13
imp 201 13
all 202
imp 203 13
imp 204 13
all 205
imp 206 13
imp 207 13
imp 150 208
imp 209 13
imp 210 13
all 211
imp 212 13
s 79
= 26 214
imp 215 13
all 216
imp 217 13
imp 218 118
all 219
all 220
s 123
* 222 31
s 223
= 19 224
imp 225 13
all 226
imp 227 13
* 2 224
+ 229 17
= 24 230
imp 231 13
all 232
imp 233 13
imp 234 13
imp 228 235
imp 236 13
imp 237 13
imp 221 238
imp 239 13
imp 240 13
imp 78 241
imp 242 13
imp 243 13
all 244
imp 245 13
imp 246 13
all 247
imp 248 13
v n12
s 250
+ 251 2
= 252 182
imp 253 13
all 254
imp 255 13
+ 187 250
= 24 257
imp 258 13
all 259
imp 260 13
imp 261 13
imp 256 262
imp 263 13
imp 264 13
imp 177 265
imp 266 13
imp 267 13
imp 78 268
imp 269 13
imp 270 13
all 271
imp 272 13
imp 273 13
all 274
imp 275 13
imp 276 13
imp 249 277
imp 278 13
imp 279 13
all 280
imp 281 13
v n10
s 283
+ 284 2
v n7
= 285 286
imp 287 13
all 288
imp 289 13
+ 286 2
v n9
= 291 292
imp 293 13
all 294
imp 295 13
v n8
+ 297 2
* 178 286
= 298 299
imp 300 13
all 301
imp 302 13
* 9 0
= 304 4
* 286 286
+ 306 0
v n6
* 308 308
* 250 309
+ 310 9
= 307 311
+ 5 2
+ 308 9
= 313 314
imp 315 13
all 316
imp 317 13
s 314
+ 319 2
* 8 178
+ 321 6
= 320 322
imp 323 13
all 324
imp 325 13
imp 326 13
imp 318 327
imp 328 13
imp 329 13
imp 312 330
imp 331 13
imp 332 13
imp 305 333
imp 334 13
= 3 314
imp 336 13
all 337
imp 338 13
+ 9 0
* 340 31
+ 341 17
= 342 286
imp 343 13
imp 339 344
imp 345 13
= 19 314
imp 347 13
all 348
imp 349 13
* 340 2
+ 351 24
= 352 308
imp 353 13
imp 350 354
imp 355 13
s 308
+ 357 2
= 358 322
imp 359 13
all 360
imp 361 13
s 9
+ 363 2
= 364 322
imp 365 13
all 366
imp 367 13
= 3 322
imp 369 13
all 370
imp 371 13
= 19 322
imp 373 13
all 374
imp 375 13
* 8 250
+ 377 6
* 378 9
+ 379 0
* 378 380
+ 381 17
* 378 382
+ 383 24
= 283 384
imp 385 13
imp 376 386
imp 387 13
imp 388 13
imp 372 389
imp 390 13
imp 391 13
imp 368 392
imp 393 13
imp 394 13
imp 362 395
imp 396 13
imp 397 13
imp 356 398
imp 399 13
imp 400 13
imp 346 401
imp 402 13
imp 403 13
imp 335 404
imp 405 13
imp 406 13
imp 303 407
imp 408 13
imp 409 13
imp 296 410
imp 411 13
imp 412 13
imp 290 413
imp 414 13
imp 415 13
imp 282 416
imp 417 13
imp 418 13
imp 213 419
imp 420 13
imp 421 13
all 422
imp 423 13
imp 424 13
all 425
imp 426 13
imp 427 13
all 428
imp 429 13
imp 430 13
all 431
imp 432 13
imp 433 13
all 434
imp 435 13
imp 436 13
all 437
imp 438 13
imp 439 13
all 440
imp 441 13
imp 442 13
all 443
imp 444 13
imp 445 13
all 446
imp 447 13
imp 448 13
all 449
hyp
* 8 0
+ 452 6
* 453 453
* 453 454
* 453 455
= 26 456
imp 457 13
all 458
imp 459 13
= 19 48
imp 461 13
all 462
imp 463 13
* 8 308
+ 465 6
* 466 466
* 466 467
* 466 468
= 3 469
imp 470 13
all 471
imp 472 13
* 8 286
+ 474 6
* 475 475
* 475 476
* 475 477
= 364 478
imp 479 13
all 480
imp 481 13
* 8 297
+ 483 6
* 484 484
* 484 485
* 484 486
= 358 487
imp 488 13
all 489
imp 490 13
s 286
+ 492 2
* 8 292
+ 494 6
* 495 495
* 495 496
* 495 497
= 493 498
imp 499 13
all 500
imp 501 13
s 297
+ 503 2
* 8 283
+ 505 6
* 506 506
* 506 507
* 506 508
= 504 509
imp 510 13
all 511
imp 512 13
s 292
+ 514 2
v n11
* 8 516
+ 517 6
* 518 518
* 518 519
* 518 520
= 515 521
imp 522 13
all 523
imp 524 13
* 378 378
* 378 526
* 378 527
= 285 528
imp 529 13
all 530
imp 531 13
s 516
+ 533 2
* 322 322
* 322 535
* 322 536
= 534 537
imp 538 13
all 539
imp 540 13
v n14
* 8 542
+ 543 6
* 544 544
* 544 545
* 544 546
= 33 547
imp 548 13
all 549
imp 550 13
= 2 516
refl 283
law 553
subst 552 283 384 451 554
= 493 544
imp 556 13
all 557
imp 558 13
= 358 544
imp 560 13
all 561
imp 562 13
= 364 544
imp 564 13
all 565
imp 566 13
= 33 544
imp 568 13
all 569
imp 570 13
* 544 286
+ 572 308
* 544 573
+ 574 9
* 544 575
+ 576 31
s 577
+ 578 2
= 579 547
imp 580 13
all 581
imp 582 13
imp 571 583
imp 567 584
imp 563 585
imp 559 586
* 8 122
+ 588 6
= 504 589
imp 590 13
all 591
imp 592 13
= 493 589
imp 594 13
all 595
imp 596 13
= 26 589
imp 598 13
all 599
imp 600 13
= 33 589
imp 602 13
all 603
imp 604 13
* 589 297
+ 606 286
* 589 607
+ 608 24
* 589 609
+ 610 31
s 611
+ 612 2
* 589 589
* 589 614
* 589 615
= 613 616
imp 617 13
all 618
imp 619 13
imp 605 620
imp 601 621
imp 597 622
imp 593 623
all 624
v n16
* 8 626
+ 627 6
= 515 628
imp 629 13
all 630
imp 631 13
= 19 628
imp 633 13
all 634
imp 635 13
= 26 628
imp 637 13
all 638
imp 639 13
= 33 628
imp 641 13
all 642
imp 643 13
* 628 292
+ 645 17
* 628 646
+ 647 24
* 628 648
+ 649 31
s 650
+ 651 2
* 628 628
* 628 653
* 628 654
= 652 655
imp 656 13
all 657
imp 658 13
imp 644 659
imp 640 660
imp 636 661
imp 632 662
all 663
all 664
* 8 79
+ 666 6
= 3 667
imp 668 13
all 669
imp 670 13
= 19 667
imp 672 13
all 673
imp 674 13
= 26 667
imp 676 13
all 677
imp 678 13
= 33 667
imp 680 13
all 681
imp 682 13
* 667 0
+ 684 17
* 667 685
+ 686 24
* 667 687
+ 688 31
s 689
+ 690 2
* 667 667
* 667 692
* 667 693
= 691 694
imp 695 13
all 696
imp 697 13
imp 683 698
imp 679 699
imp 675 700
imp 671 701
all 702
all 703
all 704
mp 61 451 451
spec 60 250 706
spec 705 9 707
spec 665 0 708
spec 625 17 709
spec 587 24 710
mp 362 711 451
mp 368 712 451
mp 372 713 451
mp 376 714 451
subst 551 384 283 555 715
intro 716
mp 385 451 451
intro 718
intro 719
mp 387 451 720
intro 721
dne 722
mp 385 717 723
intro 724
mp 376 451 451
intro 726
intro 727
mp 387 451 728
intro 729
dne 730
mp 376 725 731
intro 732
mp 388 451 451
intro 734
intro 735
mp 390 451 736
intro 737
dne 738
mp 388 733 739
intro 740
mp 372 451 451
intro 742
intro 743
mp 390 451 744
intro 745
dne 746
mp 372 741 747
intro 748
mp 391 451 451
intro 750
intro 751
mp 393 451 752
intro 753
dne 754
mp 391 749 755
intro 756
mp 368 451 451
intro 758
intro 759
mp 393 451 760
intro 761
dne 762
mp 368 757 763
intro 764
mp 394 451 451
intro 766
intro 767
mp 396 451 768
intro 769
dne 770
mp 394 765 771
intro 772
mp 362 451 451
intro 774
intro 775
mp 396 451 776
intro 777
dne 778
mp 362 773 779
intro 780
mp 397 451 451
intro 782
intro 783
mp 399 451 784
intro 785
dne 786
mp 397 781 787
intro 788
mp 356 451 451
intro 790
intro 791
mp 399 451 792
intro 793
dne 794
mp 356 789 795
intro 796
mp 400 451 451
intro 798
intro 799
mp 402 451 800
intro 801
dne 802
mp 400 797 803
intro 804
mp 346 451 451
intro 806
intro 807
mp 402 451 808
intro 809
dne 810
mp 346 805 811
intro 812
mp 403 451 451
intro 814
intro 815
mp 405 451 816
intro 817
dne 818
mp 403 813 819
intro 820
mp 335 451 451
intro 822
intro 823
mp 405 451 824
intro 825
dne 826
mp 335 821 827
intro 828
mp 406 451 451
intro 830
intro 831
mp 408 451 832
intro 833
dne 834
mp 406 829 835
intro 836
mp 303 451 451
intro 838
intro 839
mp 408 451 840
intro 841
dne 842
mp 303 837 843
intro 844
mp 409 451 451
intro 846
intro 847
mp 411 451 848
intro 849
dne 850
mp 409 845 851
intro 852
mp 296 451 451
intro 854
intro 855
mp 411 451 856
intro 857
dne 858
mp 296 853 859
intro 860
mp 412 451 451
intro 862
intro 863
mp 414 451 864
intro 865
dne 866
mp 412 861 867
intro 868
mp 290 451 451
intro 870
intro 871
mp 414 451 872
intro 873
dne 874
mp 290 869 875
intro 876
mp 415 451 451
intro 878
intro 879
mp 417 451 880
intro 881
dne 882
mp 415 877 883
intro 884
mp 282 451 451
intro 886
intro 887
mp 417 451 888
intro 889
dne 890
mp 282 885 891
intro 892
mp 418 451 451
intro 894
intro 895
mp 420 451 896
intro 897
dne 898
mp 418 893 899
intro 900
mp 213 451 451
intro 902
intro 903
mp 420 451 904
intro 905
dne 906
mp 213 901 907
intro 908
mp 421 909 451
mp 541 451 910
intro 911
gen 912
mp 423 451 913
intro 914
dne 915
mp 532 451 916
intro 917
gen 918
mp 426 451 919
intro 920
dne 921
mp 525 451 922
intro 923
gen 924
mp 429 451 925
intro 926
dne 927
mp 513 451 928
intro 929
gen 930
mp 432 451 931
intro 932
dne 933
mp 502 451 934
intro 935
gen 936
mp 435 451 937
intro 938
dne 939
mp 491 451 940
intro 941
gen 942
mp 438 451 943
intro 944
dne 945
mp 482 451 946
intro 947
gen 948
mp 441 451 949
intro 950
dne 951
mp 473 451 952
intro 953
gen 954
mp 444 451 955
intro 956
dne 957
mp 464 451 958
intro 959
gen 960
mp 447 451 961
intro 962
dne 963
mp 460 451 964
intro 965
gen 966
mp 450 451 967
intro 968
dne 969
intro 970
gen 971
gen 972
gen 973
intro 974
intro 975
intro 451
mp 62 976 977"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxClabelLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4)) + n5) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))) → False)) → False)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n1)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, (((n6 + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, (((n5 + n13) = (n0 * n6)) → False)) → False) → (((((((n7 * n8) = 0) → ((((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) → (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (n7 + n8)) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n11) + n9) = n5) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n12) + n10) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → (∃ n5 : Nat, (((Nat.succ (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4)) + n5) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)))))))))) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n1))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n6)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n4)) ∧ ((∃ n13 : Nat, ((n5 + n13) = (n0 * n6))) ∧ ((((n7 * n8) = 0) ∧ ((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (n7 + n8))) ∧ (∃ n13 : Nat, (((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n11) + n9) = n5)) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n12) + n10) = n6)) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10)))))))))))))))))))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))))))) :=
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
end PellApproxClabelLinked
