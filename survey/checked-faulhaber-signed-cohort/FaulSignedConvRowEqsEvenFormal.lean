import Replay
import FaulSignedConvRowEqsEvenLinked
import FaulSignedConvPairREvenFormal
import FaulTransformEvenRowsBalanceFormal
import FaulTransformOddRowsBalanceFormal
namespace Peanlib.FaulSignedConvRowEqsEvenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulSignedConvRowEqsEvenLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n10
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
v n3
+ 8 1
v n13
= 9 10
imp 11 4
all 12
imp 13 4
z
s 15
+ 16 1
v n1
* 16 18
s 19
= 17 20
imp 21 4
all 22
imp 23 4
v n2
* 1 20
+ 26 15
= 25 27
imp 28 4
all 29
imp 30 4
imp 31 4
imp 24 32
imp 33 4
v n4
s 35
+ 36 1
v n5
s 38
* 39 18
s 40
= 37 41
imp 42 4
all 43
imp 44 4
* 1 41
+ 46 35
= 25 47
imp 48 4
all 49
imp 50 4
imp 51 4
imp 45 52
imp 53 4
s 18
+ 55 1
v n6
= 56 57
imp 58 4
all 59
imp 60 4
s 25
+ 62 1
s 8
* 64 35
s 65
= 63 66
imp 67 4
all 68
imp 69 4
* 1 66
+ 71 25
= 38 72
imp 73 4
all 74
imp 75 4
imp 76 4
imp 70 77
imp 78 4
v n23
* 39 80
s 81
= 63 82
imp 83 4
all 84
imp 85 4
v n24
* 1 82
+ 88 25
= 87 89
imp 90 4
all 91
imp 92 4
imp 93 4
imp 86 94
imp 95 4
s 0
+ 97 1
= 98 38
imp 99 4
all 100
imp 101 4
= 1 15
imp 102 103
+ 38 1
= 105 0
imp 106 4
all 107
imp 108 4
v n8
+ 110 8
= 111 10
s 16
+ 113 1
= 114 20
imp 115 4
all 116
imp 117 4
+ 26 16
= 25 119
imp 120 4
all 121
imp 122 4
imp 123 4
imp 118 124
imp 125 4
v n18
= 63 127
imp 128 4
all 129
imp 130 4
* 62 8
s 132
= 56 133
imp 134 4
all 135
imp 136 4
* 1 133
+ 138 18
= 35 139
imp 140 4
all 141
imp 142 4
imp 143 4
imp 137 144
imp 145 4
* 62 18
s 147
+ 148 1
s 62
* 150 8
s 151
= 149 152
imp 153 4
all 154
imp 155 4
* 1 152
+ 157 147
= 35 158
imp 159 4
all 160
imp 161 4
imp 162 4
imp 156 163
imp 164 4
imp 146 165
imp 131 166
all 167
all 168
+ 39 1
v n16
s 171
* 172 18
s 173
= 170 174
imp 175 4
all 176
imp 177 4
* 1 174
+ 179 38
= 25 180
imp 181 4
all 182
imp 183 4
imp 184 4
imp 178 185
imp 186 4
imp 187 4
imp 169 188
imp 189 4
imp 190 4
imp 126 191
imp 192 4
imp 193 4
all 194
imp 195 4
imp 196 4
all 197
imp 198 4
= 63 10
imp 200 4
all 201
imp 202 4
imp 203 166
all 204
all 205
v n11
s 207
* 208 18
s 209
= 37 210
imp 211 4
all 212
imp 213 4
* 1 210
+ 215 35
= 25 216
imp 217 4
all 218
imp 219 4
imp 220 4
imp 214 221
imp 222 4
imp 223 4
imp 206 224
imp 225 4
imp 226 4
imp 126 227
imp 228 4
imp 229 4
all 230
imp 231 4
imp 232 4
all 233
imp 234 4
= 63 110
imp 236 4
all 237
imp 238 4
imp 239 166
all 240
all 241
+ 64 1
s 57
* 244 18
s 245
= 243 246
imp 247 4
all 248
imp 249 4
* 1 246
+ 251 8
= 25 252
imp 253 4
all 254
imp 255 4
imp 256 4
imp 250 257
imp 258 4
imp 259 4
imp 242 260
imp 261 4
imp 262 4
imp 126 263
imp 264 4
imp 265 4
all 266
imp 267 4
imp 268 4
all 269
imp 270 4
* 18 1
* 272 35
= 273 25
imp 274 4
imp 271 275
imp 276 4
imp 277 4
imp 235 278
imp 279 4
imp 280 4
imp 199 281
imp 282 4
imp 283 4
imp 112 284
imp 285 4
imp 286 4
all 287
imp 288 4
imp 289 4
all 290
imp 291 4
imp 292 4
all 293
imp 294 4
imp 295 4
all 296
imp 297 4
imp 109 298
imp 299 4
imp 104 300
imp 301 4
= 25 272
imp 303 4
imp 302 304
imp 305 4
imp 306 4
imp 96 307
imp 308 4
imp 309 4
all 310
imp 311 4
imp 312 4
all 313
imp 314 4
+ 25 18
s 316
+ 317 1
s 64
* 319 35
s 320
= 318 321
imp 322 4
all 323
imp 324 4
* 1 321
+ 326 316
= 38 327
imp 328 4
all 329
imp 330 4
imp 331 4
imp 325 332
imp 333 4
imp 334 4
imp 315 335
imp 336 4
imp 337 4
imp 79 338
imp 339 4
imp 340 4
all 341
imp 342 4
imp 343 4
all 344
imp 345 4
imp 61 346
all 347
imp 348 4
imp 54 349
imp 350 4
imp 351 4
imp 34 352
imp 353 4
imp 354 4
all 355
imp 356 4
imp 357 4
all 358
imp 359 4
= 243 41
imp 361 4
all 362
imp 363 4
+ 46 8
= 25 365
imp 366 4
all 367
imp 368 4
imp 369 4
imp 364 370
imp 371 4
v n21
* 39 373
s 374
= 63 375
imp 376 4
all 377
imp 378 4
v n22
* 1 375
+ 381 25
= 380 382
imp 383 4
all 384
imp 385 4
imp 386 4
imp 379 387
imp 388 4
imp 389 307
imp 390 4
imp 391 4
all 392
imp 393 4
imp 394 4
all 395
imp 396 4
imp 397 335
imp 398 4
imp 399 4
imp 79 400
imp 401 4
imp 402 4
all 403
imp 404 4
imp 405 4
all 406
imp 407 4
imp 61 408
all 409
imp 410 4
imp 372 411
imp 412 4
imp 413 4
imp 34 414
imp 415 4
imp 416 4
all 417
imp 418 4
imp 419 4
all 420
imp 421 4
* 25 207
+ 1 423
= 18 424
imp 422 425
imp 360 426
imp 14 427
all 428
all 429
all 430
v n12
s 432
* 433 18
s 434
= 98 435
imp 436 4
all 437
imp 438 4
* 1 435
+ 440 0
= 25 441
imp 442 4
all 443
imp 444 4
imp 445 4
imp 439 446
imp 447 4
= 56 10
imp 449 4
all 450
imp 451 4
s 127
+ 453 1
= 454 57
imp 455 4
all 456
imp 457 4
imp 458 103
+ 57 1
= 460 127
imp 461 4
all 462
imp 463 4
v n9
+ 465 8
= 466 373
v n26
= 63 468
imp 469 4
all 470
imp 471 4
imp 472 166
all 473
all 474
s 87
* 476 18
s 477
= 170 478
imp 479 4
all 480
imp 481 4
* 1 478
+ 483 38
= 25 484
imp 485 4
all 486
imp 487 4
imp 488 4
imp 482 489
imp 490 4
imp 491 4
imp 475 492
imp 493 4
imp 494 4
imp 126 495
imp 496 4
imp 497 4
all 498
imp 499 4
imp 500 4
all 501
imp 502 4
v n14
= 63 504
imp 505 4
all 506
imp 507 4
imp 508 166
all 509
all 510
= 37 435
imp 512 4
all 513
imp 514 4
+ 440 35
= 25 516
imp 517 4
all 518
imp 519 4
imp 520 4
imp 515 521
imp 522 4
imp 523 4
imp 511 524
imp 525 4
imp 526 4
imp 126 527
imp 528 4
imp 529 4
all 530
imp 531 4
imp 532 4
all 533
imp 534 4
imp 535 278
imp 536 4
imp 537 4
imp 503 538
imp 539 4
imp 540 4
imp 467 541
imp 542 4
imp 543 4
all 544
imp 545 4
imp 546 4
all 547
imp 548 4
imp 549 4
all 550
imp 551 4
imp 552 4
all 553
imp 554 4
imp 464 555
imp 556 4
imp 459 557
imp 558 4
= 57 2
imp 560 4
all 561
imp 562 4
= 25 1
imp 563 564
imp 563 4
= 25 15
imp 566 567
imp 568 4
imp 565 569
imp 570 4
imp 571 4
imp 559 572
imp 573 4
imp 574 4
all 575
imp 576 4
v n20
* 39 578
s 579
= 56 580
imp 581 4
all 582
imp 583 4
* 1 580
+ 585 18
= 373 586
imp 587 4
all 588
imp 589 4
imp 590 4
imp 584 591
imp 592 4
imp 593 304
imp 594 4
imp 595 4
imp 577 596
imp 597 4
imp 598 4
all 599
imp 600 4
imp 601 4
all 602
imp 603 4
imp 604 335
imp 605 4
imp 606 4
imp 79 607
imp 608 4
imp 609 4
all 610
imp 611 4
imp 612 4
all 613
imp 614 4
imp 452 615
all 616
imp 617 4
imp 448 618
imp 619 4
imp 620 4
imp 34 621
imp 622 4
imp 623 4
all 624
imp 625 4
imp 626 4
all 627
imp 628 4
s 465
+ 630 1
= 631 435
imp 632 4
all 633
imp 634 4
+ 440 465
= 25 636
imp 637 4
all 638
imp 639 4
imp 640 4
imp 635 641
imp 642 4
imp 566 564
imp 563 567
imp 645 4
imp 644 646
imp 647 4
imp 648 4
imp 559 649
imp 650 4
imp 651 4
all 652
imp 653 4
imp 654 596
imp 655 4
imp 656 4
all 657
imp 658 4
imp 659 4
all 660
imp 661 4
imp 662 335
imp 663 4
imp 664 4
imp 79 665
imp 666 4
imp 667 4
all 668
imp 669 4
imp 670 4
all 671
imp 672 4
imp 452 673
all 674
imp 675 4
imp 643 676
imp 677 4
imp 678 4
imp 34 679
imp 680 4
imp 681 4
all 682
imp 683 4
imp 684 4
all 685
imp 686 4
s 110
+ 688 1
= 689 435
imp 690 4
all 691
imp 692 4
+ 440 110
= 25 694
imp 695 4
all 696
imp 697 4
imp 698 4
imp 693 699
imp 700 4
* 39 127
s 702
= 56 703
imp 704 4
all 705
imp 706 4
v n19
* 1 703
+ 709 18
= 708 710
imp 711 4
all 712
imp 713 4
imp 714 4
imp 707 715
imp 716 4
imp 717 304
imp 718 4
imp 719 4
imp 577 720
imp 721 4
imp 722 4
all 723
imp 724 4
imp 725 4
all 726
imp 727 4
imp 728 335
imp 729 4
imp 730 4
imp 79 731
imp 732 4
imp 733 4
all 734
imp 735 4
imp 736 4
all 737
imp 738 4
imp 452 739
all 740
imp 741 4
imp 701 742
imp 743 4
imp 744 4
imp 34 745
imp 746 4
imp 747 4
all 748
imp 749 4
imp 750 4
all 751
imp 752 4
v n7
s 754
+ 755 1
= 756 435
imp 757 4
all 758
imp 759 4
+ 440 754
= 25 761
imp 762 4
all 763
imp 764 4
imp 765 4
imp 760 766
imp 767 4
imp 654 720
imp 769 4
imp 770 4
all 771
imp 772 4
imp 773 4
all 774
imp 775 4
imp 776 335
imp 777 4
imp 778 4
imp 79 779
imp 780 4
imp 781 4
all 782
imp 783 4
imp 784 4
all 785
imp 786 4
imp 452 787
all 788
imp 789 4
imp 768 790
imp 791 4
imp 792 4
imp 34 793
imp 794 4
imp 795 4
all 796
imp 797 4
imp 798 4
all 799
imp 800 4
+ 244 1
= 802 435
imp 803 4
all 804
imp 805 4
+ 440 57
= 25 807
imp 808 4
all 809
imp 810 4
imp 811 4
imp 806 812
imp 813 4
= 63 580
imp 815 4
all 816
imp 817 4
+ 585 25
= 373 819
imp 820 4
all 821
imp 822 4
imp 823 4
imp 818 824
imp 825 4
v n17
s 827
+ 828 1
= 829 38
imp 830 4
all 831
imp 832 4
imp 833 103
= 105 827
imp 835 4
all 836
imp 837 4
= 111 578
v n25
= 63 840
imp 841 4
all 842
imp 843 4
imp 844 166
all 845
all 846
s 80
* 848 18
s 849
= 170 850
imp 851 4
all 852
imp 853 4
* 1 850
+ 855 38
= 25 856
imp 857 4
all 858
imp 859 4
imp 860 4
imp 854 861
imp 862 4
imp 863 4
imp 847 864
imp 865 4
imp 866 4
imp 126 867
imp 868 4
imp 869 4
all 870
imp 871 4
imp 872 4
all 873
imp 874 4
imp 875 281
imp 876 4
imp 877 4
imp 839 878
imp 879 4
imp 880 4
all 881
imp 882 4
imp 883 4
all 884
imp 885 4
imp 886 4
all 887
imp 888 4
imp 889 4
all 890
imp 891 4
imp 838 892
imp 893 4
imp 834 894
imp 895 4
imp 896 304
imp 897 4
imp 898 4
imp 826 899
imp 900 4
imp 901 4
all 902
imp 903 4
imp 904 4
all 905
imp 906 4
imp 907 335
imp 908 4
imp 909 4
imp 79 910
imp 911 4
imp 912 4
all 913
imp 914 4
imp 915 4
all 916
imp 917 4
imp 452 918
all 919
imp 920 4
imp 814 921
imp 922 4
imp 923 4
imp 34 924
imp 925 4
imp 926 4
all 927
imp 928 4
imp 929 4
all 930
imp 931 4
= 170 435
imp 933 4
all 934
imp 935 4
+ 440 38
= 25 937
imp 938 4
all 939
imp 940 4
imp 941 4
imp 936 942
imp 943 4
= 63 703
imp 945 4
all 946
imp 947 4
+ 709 25
= 708 949
imp 950 4
all 951
imp 952 4
imp 953 4
imp 948 954
imp 955 4
imp 956 899
imp 957 4
imp 958 4
all 959
imp 960 4
imp 961 4
all 962
imp 963 4
imp 964 335
imp 965 4
imp 966 4
imp 79 967
imp 968 4
imp 969 4
all 970
imp 971 4
imp 972 4
all 973
imp 974 4
imp 452 975
all 976
imp 977 4
imp 944 978
imp 979 4
imp 980 4
imp 34 981
imp 982 4
imp 983 4
all 984
imp 985 4
imp 986 4
all 987
imp 988 4
= 170 16
imp 990 4
all 991
imp 992 4
imp 993 103
= 17 38
imp 995 4
all 996
imp 997 4
+ 16 8
= 999 110
= 170 210
imp 1001 4
all 1002
imp 1003 4
+ 215 38
= 25 1005
imp 1006 4
all 1007
imp 1008 4
imp 1009 4
imp 1004 1010
imp 1011 4
imp 1012 4
imp 206 1013
imp 1014 4
imp 1015 4
imp 126 1016
imp 1017 4
imp 1018 4
all 1019
imp 1020 4
imp 1021 4
all 1022
imp 1023 4
= 63 16
imp 1025 4
all 1026
imp 1027 4
imp 1028 166
all 1029
all 1030
* 113 18
s 1032
= 37 1033
imp 1034 4
all 1035
imp 1036 4
* 1 1033
+ 1038 35
= 25 1039
imp 1040 4
all 1041
imp 1042 4
imp 1043 4
imp 1037 1044
imp 1045 4
imp 1046 4
imp 1031 1047
imp 1048 4
imp 1049 4
imp 126 1050
imp 1051 4
imp 1052 4
all 1053
imp 1054 4
imp 1055 4
all 1056
imp 1057 4
imp 1058 278
imp 1059 4
imp 1060 4
imp 1024 1061
imp 1062 4
imp 1063 4
imp 1000 1064
imp 1065 4
imp 1066 4
all 1067
imp 1068 4
imp 1069 4
all 1070
imp 1071 4
imp 1072 4
all 1073
imp 1074 4
imp 1075 4
all 1076
imp 1077 4
imp 998 1078
imp 1079 4
imp 994 1080
imp 1081 4
imp 1082 304
imp 1083 4
imp 1084 4
imp 577 1085
imp 1086 4
imp 1087 4
all 1088
imp 1089 4
imp 1090 4
all 1091
imp 1092 4
imp 1093 335
imp 1094 4
imp 1095 4
imp 79 1096
imp 1097 4
imp 1098 4
all 1099
imp 1100 4
imp 1101 4
all 1102
imp 1103 4
imp 452 1104
all 1105
imp 1106 4
imp 523 1107
imp 1108 4
imp 1109 4
imp 34 1110
imp 1111 4
imp 1112 4
all 1113
imp 1114 4
imp 1115 4
all 1116
imp 1117 4
= 243 435
imp 1119 4
all 1120
imp 1121 4
+ 440 8
= 25 1123
imp 1124 4
all 1125
imp 1126 4
imp 1127 4
imp 1122 1128
imp 1129 4
imp 654 1085
imp 1131 4
imp 1132 4
all 1133
imp 1134 4
imp 1135 4
all 1136
imp 1137 4
imp 1138 335
imp 1139 4
imp 1140 4
imp 79 1141
imp 1142 4
imp 1143 4
all 1144
imp 1145 4
imp 1146 4
all 1147
imp 1148 4
imp 452 1149
all 1150
imp 1151 4
imp 1130 1152
imp 1153 4
imp 1154 4
imp 34 1155
imp 1156 4
imp 1157 4
all 1158
imp 1159 4
imp 1160 4
all 1161
imp 1162 4
+ 8 465
+ 18 207
* 432 38
+ 1165 1166
= 1164 1167
+ 25 110
+ 1 0
* 432 35
+ 1170 1171
= 1169 1172
+ 8 754
= 1174 25
+ 18 57
= 1176 1
imp 1177 4
imp 1175 1178
imp 1179 4
imp 1180 4
imp 1173 1181
imp 1182 4
imp 1183 4
imp 1168 1184
imp 1185 4
imp 1186 4
all 1187
imp 1188 4
imp 1189 4
all 1190
imp 1191 4
imp 1192 4
all 1193
imp 1194 4
imp 1195 4
all 1196
imp 1197 4
imp 1163 1198
imp 1118 1199
imp 989 1200
imp 932 1201
imp 801 1202
imp 753 1203
imp 687 1204
imp 629 1205
imp 431 1206
imp 7 1207
all 1208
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
all 1221"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSignedConvRowEqsEvenLinked.target = (.imp Peanlib.FaulSignedConvPairREvenFormal.fullTarget (.imp Peanlib.FaulTransformEvenRowsBalanceFormal.fullTarget (.imp Peanlib.FaulTransformOddRowsBalanceFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulSignedConvPairREvenFormal.fullTarget (.imp Peanlib.FaulTransformEvenRowsBalanceFormal.fullTarget (.imp Peanlib.FaulTransformOddRowsBalanceFormal.fullTarget fullTarget))) := terminalExact ▸ FaulSignedConvRowEqsEvenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulSignedConvPairREvenFormal.fullTarget)
    Peanlib.FaulSignedConvPairREvenFormal.fullPA.2.1 h0 Peanlib.FaulSignedConvPairREvenFormal.fullDerivation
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
end Peanlib.FaulSignedConvRowEqsEvenFormal
#print axioms Peanlib.FaulSignedConvRowEqsEvenFormal.fullTargetExact
#print axioms Peanlib.FaulSignedConvRowEqsEvenFormal.fullDerivation
#print axioms Peanlib.FaulSignedConvRowEqsEvenFormal.fullPA
#print axioms Peanlib.FaulSignedConvRowEqsEvenFormal.exportedNegative
