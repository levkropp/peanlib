import Replay
import FaulUniformConvolutionLinked
import FaulUniformConvolutionStepFormal
namespace Peanlib.FaulUniformConvolutionFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulUniformConvolutionLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n12
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n13
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n10
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n11
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
s 33
= 12 71
imp 72 6
all 73
imp 74 6
* 11 0
s 76
= 32 77
imp 78 6
all 79
imp 80 6
v n4
* 2 77
+ 83 30
= 82 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 81 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 82 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 75 111
all 112
all 113
v n5
s 115
+ 116 2
v n8
s 118
s 119
* 120 30
s 121
= 117 122
imp 123 6
all 124
imp 125 6
* 2 122
+ 127 115
= 10 128
imp 129 6
all 130
imp 131 6
imp 132 6
imp 126 133
imp 134 6
imp 135 6
imp 114 136
imp 137 6
imp 138 6
imp 70 139
imp 140 6
imp 141 6
all 142
imp 143 6
imp 144 6
all 145
imp 146 6
+ 53 2
= 148 57
imp 149 6
all 150
imp 151 6
+ 62 51
= 10 153
imp 154 6
all 155
imp 156 6
imp 157 6
imp 152 158
imp 159 6
s 82
+ 161 2
* 119 30
s 163
= 162 164
imp 165 6
all 166
imp 167 6
* 2 164
+ 169 82
= 10 170
imp 171 6
all 172
imp 173 6
imp 174 6
imp 168 175
imp 176 6
= 32 4
imp 178 6
all 179
imp 180 6
* 1 82
s 182
= 12 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 10
= 115 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
v n22
* 116 197
s 198
= 12 199
imp 200 6
all 201
imp 202 6
v n23
* 2 199
+ 205 10
= 204 206
imp 207 6
all 208
imp 209 6
imp 210 6
imp 203 211
imp 212 6
v n21
= 12 214
imp 215 6
all 216
imp 217 6
imp 218 111
all 219
all 220
v n6
s 222
+ 223 2
v n19
s 225
* 226 30
s 227
= 224 228
imp 229 6
all 230
imp 231 6
* 2 228
+ 233 222
= 10 234
imp 235 6
all 236
imp 237 6
imp 238 6
imp 232 239
imp 240 6
imp 241 6
imp 221 242
imp 243 6
imp 244 6
imp 70 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 250 6
all 251
imp 252 6
s 20
= 12 254
imp 255 6
all 256
imp 257 6
imp 258 111
all 259
all 260
s 40
s 262
* 263 30
s 264
= 117 265
imp 266 6
all 267
imp 268 6
* 2 265
+ 270 115
= 10 271
imp 272 6
all 273
imp 274 6
imp 275 6
imp 269 276
imp 277 6
imp 278 6
imp 261 279
imp 280 6
imp 281 6
imp 70 282
imp 283 6
imp 284 6
all 285
imp 286 6
imp 287 6
all 288
imp 289 6
= 10 51
= 30 51
imp 291 292
= 148 0
imp 294 6
all 295
imp 296 6
= 32 82
imp 298 6
all 299
imp 300 6
* 0 10
+ 302 2
= 303 82
imp 304 6
imp 301 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 297 310
imp 311 6
imp 293 312
imp 313 6
v n17
s 315
s 316
+ 317 2
= 318 4
imp 319 6
all 320
imp 321 6
= 2 51
imp 322 323
+ 4 2
= 325 316
imp 326 6
all 327
imp 328 6
+ 13 0
v n20
s 331
= 330 332
v n25
s 334
= 12 335
imp 336 6
all 337
imp 338 6
imp 339 111
all 340
all 341
s 204
s 343
* 344 30
s 345
= 117 346
imp 347 6
all 348
imp 349 6
* 2 346
+ 351 115
= 10 352
imp 353 6
all 354
imp 355 6
imp 356 6
imp 350 357
imp 358 6
imp 359 6
imp 342 360
imp 361 6
imp 362 6
imp 70 363
imp 364 6
imp 365 6
all 366
imp 367 6
imp 368 6
all 369
imp 370 6
= 12 315
imp 372 6
all 373
imp 374 6
imp 375 111
all 376
all 377
v n15
s 379
* 380 30
s 381
= 162 382
imp 383 6
all 384
imp 385 6
* 2 382
+ 387 82
= 10 388
imp 389 6
all 390
imp 391 6
imp 392 6
imp 386 393
imp 394 6
imp 395 6
imp 378 396
imp 397 6
imp 398 6
imp 70 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
= 12 118
imp 408 6
all 409
imp 410 6
imp 411 111
all 412
all 413
* 223 30
s 415
= 3 416
imp 417 6
all 418
imp 419 6
* 2 416
+ 421 0
= 10 422
imp 423 6
all 424
imp 425 6
imp 426 6
imp 420 427
imp 428 6
imp 429 6
imp 414 430
imp 431 6
imp 432 6
imp 70 433
imp 434 6
imp 435 6
all 436
imp 437 6
imp 438 6
all 439
imp 440 6
* 50 82
= 442 10
imp 443 6
imp 441 444
imp 445 6
imp 446 6
imp 407 447
imp 448 6
imp 449 6
imp 371 450
imp 451 6
imp 452 6
imp 333 453
imp 454 6
imp 455 6
all 456
imp 457 6
imp 458 6
all 459
imp 460 6
imp 461 6
all 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 329 467
imp 468 6
imp 324 469
imp 470 6
= 82 50
imp 472 6
imp 471 473
imp 474 6
imp 475 6
imp 314 476
imp 477 6
imp 478 6
imp 290 479
imp 480 6
imp 481 6
imp 253 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 493 6
all 494
imp 495 6
* 2 30
= 10 497
imp 498 6
imp 496 499
imp 500 6
imp 501 6
imp 213 502
imp 503 6
imp 504 6
all 505
imp 506 6
imp 507 6
all 508
imp 509 6
+ 10 30
s 511
+ 512 2
s 1
* 514 82
s 515
= 513 516
imp 517 6
all 518
imp 519 6
* 2 516
+ 521 511
= 115 522
imp 523 6
all 524
imp 525 6
imp 526 6
imp 520 527
imp 528 6
imp 529 6
imp 510 530
imp 531 6
imp 532 6
imp 196 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
imp 181 541
all 542
imp 543 6
imp 177 544
imp 545 6
imp 546 6
imp 160 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
= 3 164
imp 556 6
all 557
imp 558 6
+ 169 0
= 10 560
imp 561 6
all 562
imp 563 6
imp 564 6
imp 559 565
imp 566 6
* 116 331
s 568
= 12 569
imp 570 6
all 571
imp 572 6
* 2 569
+ 574 10
= 214 575
imp 576 6
all 577
imp 578 6
imp 579 6
imp 573 580
imp 581 6
imp 582 502
imp 583 6
imp 584 6
all 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 530
imp 591 6
imp 592 6
imp 196 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 6
all 599
imp 600 6
imp 181 601
all 602
imp 603 6
imp 567 604
imp 605 6
imp 606 6
imp 160 607
imp 608 6
imp 609 6
all 610
imp 611 6
imp 612 6
all 613
imp 614 6
+ 82 30
+ 10 2
+ 0 617
= 616 618
imp 619 6
imp 615 620
imp 621 6
imp 622 6
imp 555 623
imp 624 6
imp 625 6
imp 147 626
imp 627 6
imp 628 6
all 629
imp 630 6
imp 631 6
all 632
imp 633 6
imp 634 6
all 635
imp 636 6
imp 637 6
imp 52 638
imp 639 6
imp 49 640
imp 29 641
imp 9 642
all 643
all 644
all 645
* 11 222
s 647
= 32 648
imp 649 6
all 650
imp 651 6
v n7
* 2 648
+ 654 30
= 653 655
imp 656 6
all 657
imp 658 6
imp 659 6
imp 652 660
imp 661 6
s 653
+ 663 2
= 664 382
imp 665 6
all 666
imp 667 6
+ 387 653
= 10 669
imp 670 6
all 671
imp 672 6
imp 673 6
imp 668 674
imp 675 6
imp 676 6
imp 378 677
imp 678 6
imp 679 6
imp 70 680
imp 681 6
imp 682 6
all 683
imp 684 6
imp 685 6
all 686
imp 687 6
= 12 262
imp 689 6
all 690
imp 691 6
imp 692 111
all 693
all 694
s 4
s 696
* 697 30
s 698
= 224 699
imp 700 6
all 701
imp 702 6
* 2 699
+ 704 222
= 10 705
imp 706 6
all 707
imp 708 6
imp 709 6
imp 703 710
imp 711 6
imp 712 6
imp 695 713
imp 714 6
imp 715 6
imp 70 716
imp 717 6
imp 718 6
all 719
imp 720 6
imp 721 6
all 722
imp 723 6
= 0 51
imp 725 291
= 148 82
imp 727 6
all 728
imp 729 6
= 32 115
imp 731 6
all 732
imp 733 6
* 82 0
+ 735 2
= 736 115
imp 737 6
imp 734 738
imp 739 6
imp 740 6
all 741
imp 742 6
imp 730 743
imp 744 6
imp 726 745
imp 746 6
= 664 653
imp 748 6
all 749
imp 750 6
imp 751 292
+ 653 2
= 753 653
imp 754 6
all 755
imp 756 6
+ 33 0
= 758 33
= 12 379
imp 760 6
all 761
imp 762 6
imp 763 111
all 764
all 765
* 254 30
s 767
= 117 768
imp 769 6
all 770
imp 771 6
* 2 768
+ 773 115
= 10 774
imp 775 6
all 776
imp 777 6
imp 778 6
imp 772 779
imp 780 6
imp 781 6
imp 766 782
imp 783 6
imp 784 6
imp 70 785
imp 786 6
imp 787 6
all 788
imp 789 6
imp 790 6
all 791
imp 792 6
= 162 768
imp 794 6
all 795
imp 796 6
+ 773 82
= 10 798
imp 799 6
all 800
imp 801 6
imp 802 6
imp 797 803
imp 804 6
imp 805 6
imp 766 806
imp 807 6
imp 808 6
imp 70 809
imp 810 6
imp 811 6
all 812
imp 813 6
imp 814 6
all 815
imp 816 6
* 50 115
= 818 10
imp 819 6
imp 441 820
imp 821 6
imp 822 6
imp 817 823
imp 824 6
imp 825 6
imp 793 826
imp 827 6
imp 828 6
imp 759 829
imp 830 6
imp 831 6
all 832
imp 833 6
imp 834 6
all 835
imp 836 6
imp 837 6
all 838
imp 839 6
imp 840 6
all 841
imp 842 6
imp 757 843
imp 844 6
imp 752 845
imp 846 6
v n16
* 663 848
s 849
= 32 850
imp 851 6
all 852
imp 853 6
* 2 850
+ 855 30
= 315 856
imp 857 6
all 858
imp 859 6
imp 860 6
imp 854 861
imp 862 6
* 10 30
* 864 2
= 115 865
imp 866 6
imp 863 867
imp 868 6
imp 869 6
imp 847 870
imp 871 6
imp 872 6
imp 747 873
imp 874 6
imp 875 6
imp 724 876
imp 877 6
imp 878 6
imp 688 879
imp 880 6
imp 881 6
all 882
imp 883 6
imp 884 6
all 885
imp 886 6
imp 887 6
all 888
imp 889 6
imp 890 6
all 891
imp 892 6
imp 893 6
all 894
imp 895 6
imp 662 896
imp 411 897
all 898
all 899
* 11 82
s 901
= 32 902
imp 903 6
all 904
imp 905 6
* 2 902
+ 907 30
= 115 908
imp 909 6
all 910
imp 911 6
imp 912 6
imp 906 913
imp 914 6
v n14
* 663 916
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 379 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 867
imp 932 6
imp 933 6
imp 847 934
imp 935 6
imp 936 6
imp 747 937
imp 938 6
imp 939 6
imp 724 940
imp 941 6
imp 942 6
imp 688 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 915 960
imp 411 961
all 962
all 963
= 12 33
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
imp 567 6
imp 971 972
imp 973 6
imp 974 6
imp 70 975
imp 976 6
imp 977 6
all 978
imp 979 6
imp 980 6
all 981
imp 982 6
+ 0 2
= 984 4
imp 985 6
all 986
imp 987 6
* 116 30
s 989
= 162 990
imp 991 6
all 992
imp 993 6
* 2 990
+ 995 82
= 10 996
imp 997 6
all 998
imp 999 6
imp 1000 6
imp 994 1001
imp 1002 6
= 32 222
imp 1004 6
all 1005
imp 1006 6
* 116 916
s 1008
= 12 1009
imp 1010 6
all 1011
imp 1012 6
* 2 1009
+ 1014 10
= 379 1015
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
imp 1013 1020
imp 1021 6
+ 71 2
= 1023 115
imp 1024 6
all 1025
imp 1026 6
imp 1027 323
+ 115 2
= 1029 33
imp 1030 6
all 1031
imp 1032 6
+ 118 0
= 1034 20
v n18
= 12 1036
imp 1037 6
all 1038
imp 1039 6
imp 1040 111
all 1041
all 1042
s 848
* 1044 30
s 1045
= 117 1046
imp 1047 6
all 1048
imp 1049 6
* 2 1046
+ 1051 115
= 10 1052
imp 1053 6
all 1054
imp 1055 6
imp 1056 6
imp 1050 1057
imp 1058 6
imp 1059 6
imp 1043 1060
imp 1061 6
imp 1062 6
imp 70 1063
imp 1064 6
imp 1065 6
all 1066
imp 1067 6
imp 1068 6
all 1069
imp 1070 6
= 12 20
imp 1072 6
all 1073
imp 1074 6
imp 1075 111
all 1076
all 1077
* 262 30
s 1079
= 162 1080
imp 1081 6
all 1082
imp 1083 6
* 2 1080
+ 1085 82
= 10 1086
imp 1087 6
all 1088
imp 1089 6
imp 1090 6
imp 1084 1091
imp 1092 6
imp 1093 6
imp 1078 1094
imp 1095 6
imp 1096 6
imp 70 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
imp 1102 6
all 1103
imp 1104 6
imp 1105 447
imp 1106 6
imp 1107 6
imp 1071 1108
imp 1109 6
imp 1110 6
imp 1035 1111
imp 1112 6
imp 1113 6
all 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 6
all 1123
imp 1124 6
imp 1033 1125
imp 1126 6
imp 1028 1127
imp 1128 6
= 10 50
imp 1130 6
imp 1129 1131
imp 1132 6
imp 1133 6
imp 1022 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1142 530
imp 1143 6
imp 1144 6
imp 196 1145
imp 1146 6
imp 1147 6
all 1148
imp 1149 6
imp 1150 6
all 1151
imp 1152 6
imp 1007 1153
all 1154
imp 1155 6
imp 1003 1156
imp 1157 6
imp 1158 6
imp 160 1159
imp 1160 6
imp 1161 6
all 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
= 3 990
imp 1168 6
all 1169
imp 1170 6
+ 995 0
= 10 1172
imp 1173 6
all 1174
imp 1175 6
imp 1176 6
imp 1171 1177
imp 1178 6
* 116 13
s 1180
= 12 1181
imp 1182 6
all 1183
imp 1184 6
* 2 1181
+ 1186 10
= 20 1187
imp 1188 6
all 1189
imp 1190 6
imp 1191 6
imp 1185 1192
imp 1193 6
imp 1194 1134
imp 1195 6
imp 1196 6
all 1197
imp 1198 6
imp 1199 6
all 1200
imp 1201 6
imp 1202 530
imp 1203 6
imp 1204 6
imp 196 1205
imp 1206 6
imp 1207 6
all 1208
imp 1209 6
imp 1210 6
all 1211
imp 1212 6
imp 1007 1213
all 1214
imp 1215 6
imp 1179 1216
imp 1217 6
imp 1218 6
imp 160 1219
imp 1220 6
imp 1221 6
all 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
* 10 0
+ 2 1228
= 30 1229
imp 1227 1230
imp 1167 1231
imp 988 1232
all 1233
all 1234
all 1235
imp 983 1236
imp 964 1237
imp 900 1238
imp 646 1239
all 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
all 1248
all 1249"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulUniformConvolutionLinked.target = (.imp Peanlib.FaulUniformConvolutionStepFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulUniformConvolutionStepFormal.fullTarget fullTarget) := terminalExact ▸ FaulUniformConvolutionLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulUniformConvolutionStepFormal.fullTarget)
    Peanlib.FaulUniformConvolutionStepFormal.fullPA.2.1 h0 Peanlib.FaulUniformConvolutionStepFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulUniformConvolutionFormal
#print axioms Peanlib.FaulUniformConvolutionFormal.fullTargetExact
#print axioms Peanlib.FaulUniformConvolutionFormal.fullDerivation
#print axioms Peanlib.FaulUniformConvolutionFormal.fullPA
#print axioms Peanlib.FaulUniformConvolutionFormal.exportedNegative
