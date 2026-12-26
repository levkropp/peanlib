import Replay
import FaulSignedConvRowEqsOddLinked
import FaulSignedConvPairROddFormal
import FaulTransformEvenRowsBalanceFormal
import FaulTransformOddRowsBalanceFormal
namespace Peanlib.FaulSignedConvRowEqsOddFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulSignedConvRowEqsOddLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n10
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
v n3
+ 9 1
v n13
= 10 11
imp 12 4
all 13
imp 14 4
z
s 16
+ 17 1
v n1
* 17 19
s 20
= 18 21
imp 22 4
all 23
imp 24 4
v n2
* 1 21
+ 27 16
= 26 28
imp 29 4
all 30
imp 31 4
imp 32 4
imp 25 33
imp 34 4
v n4
s 36
+ 37 1
v n5
s 39
* 40 19
s 41
= 38 42
imp 43 4
all 44
imp 45 4
* 1 42
+ 47 36
= 26 48
imp 49 4
all 50
imp 51 4
imp 52 4
imp 46 53
imp 54 4
s 19
+ 56 1
v n6
= 57 58
imp 59 4
all 60
imp 61 4
s 26
+ 63 1
s 9
* 65 36
s 66
= 64 67
imp 68 4
all 69
imp 70 4
* 1 67
+ 72 26
= 39 73
imp 74 4
all 75
imp 76 4
imp 77 4
imp 71 78
imp 79 4
v n23
* 40 81
s 82
= 64 83
imp 84 4
all 85
imp 86 4
v n24
* 1 83
+ 89 26
= 88 90
imp 91 4
all 92
imp 93 4
imp 94 4
imp 87 95
imp 96 4
s 0
+ 98 1
= 99 39
imp 100 4
all 101
imp 102 4
= 1 16
imp 103 104
+ 39 1
= 106 0
imp 107 4
all 108
imp 109 4
v n8
+ 111 9
= 112 11
s 17
+ 114 1
= 115 21
imp 116 4
all 117
imp 118 4
+ 27 17
= 26 120
imp 121 4
all 122
imp 123 4
imp 124 4
imp 119 125
imp 126 4
v n18
= 64 128
imp 129 4
all 130
imp 131 4
* 63 9
s 133
= 57 134
imp 135 4
all 136
imp 137 4
* 1 134
+ 139 19
= 36 140
imp 141 4
all 142
imp 143 4
imp 144 4
imp 138 145
imp 146 4
* 63 19
s 148
+ 149 1
s 63
* 151 9
s 152
= 150 153
imp 154 4
all 155
imp 156 4
* 1 153
+ 158 148
= 36 159
imp 160 4
all 161
imp 162 4
imp 163 4
imp 157 164
imp 165 4
imp 147 166
imp 132 167
all 168
all 169
+ 40 1
v n16
s 172
* 173 19
s 174
= 171 175
imp 176 4
all 177
imp 178 4
* 1 175
+ 180 39
= 26 181
imp 182 4
all 183
imp 184 4
imp 185 4
imp 179 186
imp 187 4
imp 188 4
imp 170 189
imp 190 4
imp 191 4
imp 127 192
imp 193 4
imp 194 4
all 195
imp 196 4
imp 197 4
all 198
imp 199 4
= 64 11
imp 201 4
all 202
imp 203 4
imp 204 167
all 205
all 206
v n11
s 208
* 209 19
s 210
= 38 211
imp 212 4
all 213
imp 214 4
* 1 211
+ 216 36
= 26 217
imp 218 4
all 219
imp 220 4
imp 221 4
imp 215 222
imp 223 4
imp 224 4
imp 207 225
imp 226 4
imp 227 4
imp 127 228
imp 229 4
imp 230 4
all 231
imp 232 4
imp 233 4
all 234
imp 235 4
= 64 111
imp 237 4
all 238
imp 239 4
imp 240 167
all 241
all 242
+ 65 1
s 58
* 245 19
s 246
= 244 247
imp 248 4
all 249
imp 250 4
* 1 247
+ 252 9
= 26 253
imp 254 4
all 255
imp 256 4
imp 257 4
imp 251 258
imp 259 4
imp 260 4
imp 243 261
imp 262 4
imp 263 4
imp 127 264
imp 265 4
imp 266 4
all 267
imp 268 4
imp 269 4
all 270
imp 271 4
* 19 1
* 273 36
= 274 26
imp 275 4
imp 272 276
imp 277 4
imp 278 4
imp 236 279
imp 280 4
imp 281 4
imp 200 282
imp 283 4
imp 284 4
imp 113 285
imp 286 4
imp 287 4
all 288
imp 289 4
imp 290 4
all 291
imp 292 4
imp 293 4
all 294
imp 295 4
imp 296 4
all 297
imp 298 4
imp 110 299
imp 300 4
imp 105 301
imp 302 4
= 26 273
imp 304 4
imp 303 305
imp 306 4
imp 307 4
imp 97 308
imp 309 4
imp 310 4
all 311
imp 312 4
imp 313 4
all 314
imp 315 4
+ 26 19
s 317
+ 318 1
s 65
* 320 36
s 321
= 319 322
imp 323 4
all 324
imp 325 4
* 1 322
+ 327 317
= 39 328
imp 329 4
all 330
imp 331 4
imp 332 4
imp 326 333
imp 334 4
imp 335 4
imp 316 336
imp 337 4
imp 338 4
imp 80 339
imp 340 4
imp 341 4
all 342
imp 343 4
imp 344 4
all 345
imp 346 4
imp 62 347
all 348
imp 349 4
imp 55 350
imp 351 4
imp 352 4
imp 35 353
imp 354 4
imp 355 4
all 356
imp 357 4
imp 358 4
all 359
imp 360 4
= 244 42
imp 362 4
all 363
imp 364 4
+ 47 9
= 26 366
imp 367 4
all 368
imp 369 4
imp 370 4
imp 365 371
imp 372 4
v n21
* 40 374
s 375
= 64 376
imp 377 4
all 378
imp 379 4
v n22
* 1 376
+ 382 26
= 381 383
imp 384 4
all 385
imp 386 4
imp 387 4
imp 380 388
imp 389 4
imp 390 308
imp 391 4
imp 392 4
all 393
imp 394 4
imp 395 4
all 396
imp 397 4
imp 398 336
imp 399 4
imp 400 4
imp 80 401
imp 402 4
imp 403 4
all 404
imp 405 4
imp 406 4
all 407
imp 408 4
imp 62 409
all 410
imp 411 4
imp 373 412
imp 413 4
imp 414 4
imp 35 415
imp 416 4
imp 417 4
all 418
imp 419 4
imp 420 4
all 421
imp 422 4
* 26 208
+ 1 424
= 19 425
imp 423 426
imp 361 427
imp 15 428
all 429
all 430
all 431
v n12
s 433
* 434 19
s 435
= 99 436
imp 437 4
all 438
imp 439 4
* 1 436
+ 441 0
= 26 442
imp 443 4
all 444
imp 445 4
imp 446 4
imp 440 447
imp 448 4
= 57 11
imp 450 4
all 451
imp 452 4
s 128
+ 454 1
= 455 58
imp 456 4
all 457
imp 458 4
imp 459 104
+ 58 1
= 461 128
imp 462 4
all 463
imp 464 4
v n9
+ 466 9
= 467 374
v n26
= 64 469
imp 470 4
all 471
imp 472 4
imp 473 167
all 474
all 475
s 88
* 477 19
s 478
= 171 479
imp 480 4
all 481
imp 482 4
* 1 479
+ 484 39
= 26 485
imp 486 4
all 487
imp 488 4
imp 489 4
imp 483 490
imp 491 4
imp 492 4
imp 476 493
imp 494 4
imp 495 4
imp 127 496
imp 497 4
imp 498 4
all 499
imp 500 4
imp 501 4
all 502
imp 503 4
v n14
= 64 505
imp 506 4
all 507
imp 508 4
imp 509 167
all 510
all 511
= 38 436
imp 513 4
all 514
imp 515 4
+ 441 36
= 26 517
imp 518 4
all 519
imp 520 4
imp 521 4
imp 516 522
imp 523 4
imp 524 4
imp 512 525
imp 526 4
imp 527 4
imp 127 528
imp 529 4
imp 530 4
all 531
imp 532 4
imp 533 4
all 534
imp 535 4
imp 536 279
imp 537 4
imp 538 4
imp 504 539
imp 540 4
imp 541 4
imp 468 542
imp 543 4
imp 544 4
all 545
imp 546 4
imp 547 4
all 548
imp 549 4
imp 550 4
all 551
imp 552 4
imp 553 4
all 554
imp 555 4
imp 465 556
imp 557 4
imp 460 558
imp 559 4
= 58 2
imp 561 4
all 562
imp 563 4
= 26 1
imp 564 565
imp 564 4
= 26 16
imp 567 568
imp 569 4
imp 566 570
imp 571 4
imp 572 4
imp 560 573
imp 574 4
imp 575 4
all 576
imp 577 4
v n20
* 40 579
s 580
= 57 581
imp 582 4
all 583
imp 584 4
* 1 581
+ 586 19
= 374 587
imp 588 4
all 589
imp 590 4
imp 591 4
imp 585 592
imp 593 4
imp 594 305
imp 595 4
imp 596 4
imp 578 597
imp 598 4
imp 599 4
all 600
imp 601 4
imp 602 4
all 603
imp 604 4
imp 605 336
imp 606 4
imp 607 4
imp 80 608
imp 609 4
imp 610 4
all 611
imp 612 4
imp 613 4
all 614
imp 615 4
imp 453 616
all 617
imp 618 4
imp 449 619
imp 620 4
imp 621 4
imp 35 622
imp 623 4
imp 624 4
all 625
imp 626 4
imp 627 4
all 628
imp 629 4
s 466
+ 631 1
= 632 436
imp 633 4
all 634
imp 635 4
+ 441 466
= 26 637
imp 638 4
all 639
imp 640 4
imp 641 4
imp 636 642
imp 643 4
imp 567 565
imp 564 568
imp 646 4
imp 645 647
imp 648 4
imp 649 4
imp 560 650
imp 651 4
imp 652 4
all 653
imp 654 4
imp 655 597
imp 656 4
imp 657 4
all 658
imp 659 4
imp 660 4
all 661
imp 662 4
imp 663 336
imp 664 4
imp 665 4
imp 80 666
imp 667 4
imp 668 4
all 669
imp 670 4
imp 671 4
all 672
imp 673 4
imp 453 674
all 675
imp 676 4
imp 644 677
imp 678 4
imp 679 4
imp 35 680
imp 681 4
imp 682 4
all 683
imp 684 4
imp 685 4
all 686
imp 687 4
s 111
+ 689 1
= 690 436
imp 691 4
all 692
imp 693 4
+ 441 111
= 26 695
imp 696 4
all 697
imp 698 4
imp 699 4
imp 694 700
imp 701 4
* 40 128
s 703
= 57 704
imp 705 4
all 706
imp 707 4
v n19
* 1 704
+ 710 19
= 709 711
imp 712 4
all 713
imp 714 4
imp 715 4
imp 708 716
imp 717 4
imp 718 305
imp 719 4
imp 720 4
imp 578 721
imp 722 4
imp 723 4
all 724
imp 725 4
imp 726 4
all 727
imp 728 4
imp 729 336
imp 730 4
imp 731 4
imp 80 732
imp 733 4
imp 734 4
all 735
imp 736 4
imp 737 4
all 738
imp 739 4
imp 453 740
all 741
imp 742 4
imp 702 743
imp 744 4
imp 745 4
imp 35 746
imp 747 4
imp 748 4
all 749
imp 750 4
imp 751 4
all 752
imp 753 4
v n7
s 755
+ 756 1
= 757 436
imp 758 4
all 759
imp 760 4
+ 441 755
= 26 762
imp 763 4
all 764
imp 765 4
imp 766 4
imp 761 767
imp 768 4
imp 655 721
imp 770 4
imp 771 4
all 772
imp 773 4
imp 774 4
all 775
imp 776 4
imp 777 336
imp 778 4
imp 779 4
imp 80 780
imp 781 4
imp 782 4
all 783
imp 784 4
imp 785 4
all 786
imp 787 4
imp 453 788
all 789
imp 790 4
imp 769 791
imp 792 4
imp 793 4
imp 35 794
imp 795 4
imp 796 4
all 797
imp 798 4
imp 799 4
all 800
imp 801 4
+ 245 1
= 803 436
imp 804 4
all 805
imp 806 4
+ 441 58
= 26 808
imp 809 4
all 810
imp 811 4
imp 812 4
imp 807 813
imp 814 4
= 64 581
imp 816 4
all 817
imp 818 4
+ 586 26
= 374 820
imp 821 4
all 822
imp 823 4
imp 824 4
imp 819 825
imp 826 4
v n17
s 828
+ 829 1
= 830 39
imp 831 4
all 832
imp 833 4
imp 834 104
= 106 828
imp 836 4
all 837
imp 838 4
= 112 579
v n25
= 64 841
imp 842 4
all 843
imp 844 4
imp 845 167
all 846
all 847
s 81
* 849 19
s 850
= 171 851
imp 852 4
all 853
imp 854 4
* 1 851
+ 856 39
= 26 857
imp 858 4
all 859
imp 860 4
imp 861 4
imp 855 862
imp 863 4
imp 864 4
imp 848 865
imp 866 4
imp 867 4
imp 127 868
imp 869 4
imp 870 4
all 871
imp 872 4
imp 873 4
all 874
imp 875 4
imp 876 282
imp 877 4
imp 878 4
imp 840 879
imp 880 4
imp 881 4
all 882
imp 883 4
imp 884 4
all 885
imp 886 4
imp 887 4
all 888
imp 889 4
imp 890 4
all 891
imp 892 4
imp 839 893
imp 894 4
imp 835 895
imp 896 4
imp 897 305
imp 898 4
imp 899 4
imp 827 900
imp 901 4
imp 902 4
all 903
imp 904 4
imp 905 4
all 906
imp 907 4
imp 908 336
imp 909 4
imp 910 4
imp 80 911
imp 912 4
imp 913 4
all 914
imp 915 4
imp 916 4
all 917
imp 918 4
imp 453 919
all 920
imp 921 4
imp 815 922
imp 923 4
imp 924 4
imp 35 925
imp 926 4
imp 927 4
all 928
imp 929 4
imp 930 4
all 931
imp 932 4
= 171 436
imp 934 4
all 935
imp 936 4
+ 441 39
= 26 938
imp 939 4
all 940
imp 941 4
imp 942 4
imp 937 943
imp 944 4
= 64 704
imp 946 4
all 947
imp 948 4
+ 710 26
= 709 950
imp 951 4
all 952
imp 953 4
imp 954 4
imp 949 955
imp 956 4
imp 957 900
imp 958 4
imp 959 4
all 960
imp 961 4
imp 962 4
all 963
imp 964 4
imp 965 336
imp 966 4
imp 967 4
imp 80 968
imp 969 4
imp 970 4
all 971
imp 972 4
imp 973 4
all 974
imp 975 4
imp 453 976
all 977
imp 978 4
imp 945 979
imp 980 4
imp 981 4
imp 35 982
imp 983 4
imp 984 4
all 985
imp 986 4
imp 987 4
all 988
imp 989 4
= 171 17
imp 991 4
all 992
imp 993 4
imp 994 104
= 18 39
imp 996 4
all 997
imp 998 4
+ 17 9
= 1000 111
= 171 211
imp 1002 4
all 1003
imp 1004 4
+ 216 39
= 26 1006
imp 1007 4
all 1008
imp 1009 4
imp 1010 4
imp 1005 1011
imp 1012 4
imp 1013 4
imp 207 1014
imp 1015 4
imp 1016 4
imp 127 1017
imp 1018 4
imp 1019 4
all 1020
imp 1021 4
imp 1022 4
all 1023
imp 1024 4
= 64 17
imp 1026 4
all 1027
imp 1028 4
imp 1029 167
all 1030
all 1031
* 114 19
s 1033
= 38 1034
imp 1035 4
all 1036
imp 1037 4
* 1 1034
+ 1039 36
= 26 1040
imp 1041 4
all 1042
imp 1043 4
imp 1044 4
imp 1038 1045
imp 1046 4
imp 1047 4
imp 1032 1048
imp 1049 4
imp 1050 4
imp 127 1051
imp 1052 4
imp 1053 4
all 1054
imp 1055 4
imp 1056 4
all 1057
imp 1058 4
imp 1059 279
imp 1060 4
imp 1061 4
imp 1025 1062
imp 1063 4
imp 1064 4
imp 1001 1065
imp 1066 4
imp 1067 4
all 1068
imp 1069 4
imp 1070 4
all 1071
imp 1072 4
imp 1073 4
all 1074
imp 1075 4
imp 1076 4
all 1077
imp 1078 4
imp 999 1079
imp 1080 4
imp 995 1081
imp 1082 4
imp 1083 305
imp 1084 4
imp 1085 4
imp 578 1086
imp 1087 4
imp 1088 4
all 1089
imp 1090 4
imp 1091 4
all 1092
imp 1093 4
imp 1094 336
imp 1095 4
imp 1096 4
imp 80 1097
imp 1098 4
imp 1099 4
all 1100
imp 1101 4
imp 1102 4
all 1103
imp 1104 4
imp 453 1105
all 1106
imp 1107 4
imp 524 1108
imp 1109 4
imp 1110 4
imp 35 1111
imp 1112 4
imp 1113 4
all 1114
imp 1115 4
imp 1116 4
all 1117
imp 1118 4
= 244 436
imp 1120 4
all 1121
imp 1122 4
+ 441 9
= 26 1124
imp 1125 4
all 1126
imp 1127 4
imp 1128 4
imp 1123 1129
imp 1130 4
imp 655 1086
imp 1132 4
imp 1133 4
all 1134
imp 1135 4
imp 1136 4
all 1137
imp 1138 4
imp 1139 336
imp 1140 4
imp 1141 4
imp 80 1142
imp 1143 4
imp 1144 4
all 1145
imp 1146 4
imp 1147 4
all 1148
imp 1149 4
imp 453 1150
all 1151
imp 1152 4
imp 1131 1153
imp 1154 4
imp 1155 4
imp 35 1156
imp 1157 4
imp 1158 4
all 1159
imp 1160 4
imp 1161 4
all 1162
imp 1163 4
+ 9 466
+ 19 208
* 433 39
+ 1166 1167
= 1165 1168
+ 26 111
+ 1 0
* 433 36
+ 1171 1172
= 1170 1173
+ 26 755
= 9 1175
+ 1 58
= 19 1177
imp 1178 4
imp 1176 1179
imp 1180 4
imp 1181 4
imp 1174 1182
imp 1183 4
imp 1184 4
imp 1169 1185
imp 1186 4
imp 1187 4
all 1188
imp 1189 4
imp 1190 4
all 1191
imp 1192 4
imp 1193 4
all 1194
imp 1195 4
imp 1196 4
all 1197
imp 1198 4
imp 1164 1199
imp 1119 1200
imp 990 1201
imp 933 1202
imp 802 1203
imp 754 1204
imp 688 1205
imp 630 1206
imp 432 1207
imp 8 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvRowEqsOddLinked.target = (.imp Peanlib.FaulSignedConvPairROddFormal.fullTarget (.imp Peanlib.FaulTransformEvenRowsBalanceFormal.fullTarget (.imp Peanlib.FaulTransformOddRowsBalanceFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedConvPairROddFormal.fullTarget (.imp Peanlib.FaulTransformEvenRowsBalanceFormal.fullTarget (.imp Peanlib.FaulTransformOddRowsBalanceFormal.fullTarget fullTarget))) := terminalExact ▸ FaulSignedConvRowEqsOddLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvPairROddFormal.fullTarget)
    Peanlib.FaulSignedConvPairROddFormal.fullPA.2.1 h0 Peanlib.FaulSignedConvPairROddFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulTransformEvenRowsBalanceFormal.fullTarget)
    Peanlib.FaulTransformEvenRowsBalanceFormal.fullPA.2.1 h1 Peanlib.FaulTransformEvenRowsBalanceFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulTransformOddRowsBalanceFormal.fullTarget)
    Peanlib.FaulTransformOddRowsBalanceFormal.fullPA.2.1 h2 Peanlib.FaulTransformOddRowsBalanceFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSignedConvRowEqsOddFormal
#print axioms Peanlib.FaulSignedConvRowEqsOddFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvRowEqsOddFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvRowEqsOddFormal.fullPA
#print axioms Peanlib.FaulSignedConvRowEqsOddFormal.exportedNegative
