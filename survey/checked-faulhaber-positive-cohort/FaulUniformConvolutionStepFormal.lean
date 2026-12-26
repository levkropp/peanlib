import Replay
import FaulUniformConvolutionStepLinked
import FaulUniformSumEqFormal
import FaulWeightedConvolutionFormal
namespace Peanlib.FaulUniformConvolutionStepFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulUniformConvolutionStepLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n12
= 12 13
imp 14 6
all 15
imp 16 6
v n2
s 18
+ 19 2
v n15
* 11 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n16
* 2 23
+ 29 18
= 28 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 27 35
imp 36 6
v n1
s 38
+ 39 2
v n13
* 11 41
s 42
= 40 43
imp 44 6
all 45
imp 46 6
v n14
* 2 43
+ 49 38
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
* 38 2
z
= 58 59
s 59
s 61
+ 62 2
* 61 38
s 64
= 63 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 61
= 18 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
v n10
s 79
= 20 80
imp 81 6
all 82
imp 83 6
* 19 10
s 85
= 40 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 38
= 0 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
* 19 38
s 100
+ 101 2
s 19
* 103 10
s 104
= 102 105
imp 106 6
all 107
imp 108 6
* 2 105
+ 110 100
= 0 111
imp 112 6
all 113
imp 114 6
imp 115 6
imp 109 116
imp 117 6
imp 99 118
imp 84 119
all 120
all 121
v n5
s 123
+ 124 2
v n8
s 126
s 127
* 128 38
s 129
= 125 130
imp 131 6
all 132
imp 133 6
* 2 130
+ 135 123
= 18 136
imp 137 6
all 138
imp 139 6
imp 140 6
imp 134 141
imp 142 6
imp 143 6
imp 122 144
imp 145 6
imp 146 6
imp 78 147
imp 148 6
imp 149 6
all 150
imp 151 6
imp 152 6
all 153
imp 154 6
+ 61 2
= 156 65
imp 157 6
all 158
imp 159 6
+ 70 59
= 18 161
imp 162 6
all 163
imp 164 6
imp 165 6
imp 160 166
imp 167 6
* 127 38
s 169
= 3 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 0
= 18 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
= 40 4
imp 184 6
all 185
imp 186 6
* 11 0
s 188
= 20 189
imp 190 6
all 191
imp 192 6
* 2 189
+ 194 18
= 123 195
imp 196 6
all 197
imp 198 6
imp 199 6
imp 193 200
imp 201 6
v n25
* 124 203
s 204
= 20 205
imp 206 6
all 207
imp 208 6
v n26
* 2 205
+ 211 18
= 210 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 209 217
imp 218 6
v n21
= 20 220
imp 221 6
all 222
imp 223 6
imp 224 119
all 225
all 226
v n6
s 228
+ 229 2
v n19
s 231
* 232 38
s 233
= 230 234
imp 235 6
all 236
imp 237 6
* 2 234
+ 239 228
= 18 240
imp 241 6
all 242
imp 243 6
imp 244 6
imp 238 245
imp 246 6
imp 247 6
imp 227 248
imp 249 6
imp 250 6
imp 78 251
imp 252 6
imp 253 6
all 254
imp 255 6
imp 256 6
all 257
imp 258 6
s 41
= 20 260
imp 261 6
all 262
imp 263 6
imp 264 119
all 265
all 266
v n11
s 268
s 269
* 270 38
s 271
= 125 272
imp 273 6
all 274
imp 275 6
* 2 272
+ 277 123
= 18 278
imp 279 6
all 280
imp 281 6
imp 282 6
imp 276 283
imp 284 6
imp 285 6
imp 267 286
imp 287 6
imp 288 6
imp 78 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
= 18 59
= 38 59
imp 298 299
= 156 10
imp 301 6
all 302
imp 303 6
= 40 0
imp 305 6
all 306
imp 307 6
* 10 18
+ 309 2
= 310 0
imp 311 6
imp 308 312
imp 313 6
imp 314 6
all 315
imp 316 6
imp 304 317
imp 318 6
imp 300 319
imp 320 6
v n17
s 322
s 323
+ 324 2
= 325 4
imp 326 6
all 327
imp 328 6
= 2 59
imp 329 330
+ 4 2
= 332 323
imp 333 6
all 334
imp 335 6
+ 13 10
v n20
s 338
= 337 339
s 203
= 20 341
imp 342 6
all 343
imp 344 6
imp 345 119
all 346
all 347
v n23
s 349
s 350
* 351 38
s 352
= 125 353
imp 354 6
all 355
imp 356 6
* 2 353
+ 358 123
= 18 359
imp 360 6
all 361
imp 362 6
imp 363 6
imp 357 364
imp 365 6
imp 366 6
imp 348 367
imp 368 6
imp 369 6
imp 78 370
imp 371 6
imp 372 6
all 373
imp 374 6
imp 375 6
all 376
imp 377 6
= 20 322
imp 379 6
all 380
imp 381 6
imp 382 119
all 383
all 384
s 21
* 386 38
s 387
= 3 388
imp 389 6
all 390
imp 391 6
* 2 388
+ 393 0
= 18 394
imp 395 6
all 396
imp 397 6
imp 398 6
imp 392 399
imp 400 6
imp 401 6
imp 385 402
imp 403 6
imp 404 6
imp 78 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
= 20 126
imp 414 6
all 415
imp 416 6
imp 417 119
all 418
all 419
* 229 38
s 421
= 12 422
imp 423 6
all 424
imp 425 6
* 2 422
+ 427 10
= 18 428
imp 429 6
all 430
imp 431 6
imp 432 6
imp 426 433
imp 434 6
imp 435 6
imp 420 436
imp 437 6
imp 438 6
imp 78 439
imp 440 6
imp 441 6
all 442
imp 443 6
imp 444 6
all 445
imp 446 6
* 58 0
= 448 18
imp 449 6
imp 447 450
imp 451 6
imp 452 6
imp 413 453
imp 454 6
imp 455 6
imp 378 456
imp 457 6
imp 458 6
imp 340 459
imp 460 6
imp 461 6
all 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 467 6
all 468
imp 469 6
imp 470 6
all 471
imp 472 6
imp 336 473
imp 474 6
imp 331 475
imp 476 6
= 0 58
imp 478 6
imp 477 479
imp 480 6
imp 481 6
imp 321 482
imp 483 6
imp 484 6
imp 297 485
imp 486 6
imp 487 6
imp 259 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 493 6
all 494
imp 495 6
imp 496 6
all 497
imp 498 6
imp 499 6
all 500
imp 501 6
* 2 38
= 18 503
imp 504 6
imp 502 505
imp 506 6
imp 507 6
imp 219 508
imp 509 6
imp 510 6
all 511
imp 512 6
imp 513 6
all 514
imp 515 6
+ 18 38
s 517
+ 518 2
s 11
* 520 0
s 521
= 519 522
imp 523 6
all 524
imp 525 6
* 2 522
+ 527 517
= 123 528
imp 529 6
all 530
imp 531 6
imp 532 6
imp 526 533
imp 534 6
imp 535 6
imp 516 536
imp 537 6
imp 538 6
imp 202 539
imp 540 6
imp 541 6
all 542
imp 543 6
imp 544 6
all 545
imp 546 6
imp 187 547
all 548
imp 549 6
imp 183 550
imp 551 6
imp 552 6
imp 168 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 6
all 559
imp 560 6
= 12 170
imp 562 6
all 563
imp 564 6
+ 175 10
= 18 566
imp 567 6
all 568
imp 569 6
imp 570 6
imp 565 571
imp 572 6
* 124 349
s 574
= 20 575
imp 576 6
all 577
imp 578 6
v n24
* 2 575
+ 581 18
= 580 582
imp 583 6
all 584
imp 585 6
imp 586 6
imp 579 587
imp 588 6
imp 589 508
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 536
imp 598 6
imp 599 6
imp 202 600
imp 601 6
imp 602 6
all 603
imp 604 6
imp 605 6
all 606
imp 607 6
imp 187 608
all 609
imp 610 6
imp 573 611
imp 612 6
imp 613 6
imp 168 614
imp 615 6
imp 616 6
all 617
imp 618 6
imp 619 6
all 620
imp 621 6
+ 0 38
+ 18 2
+ 10 624
= 623 625
imp 626 6
imp 622 627
imp 628 6
imp 629 6
imp 561 630
imp 631 6
imp 632 6
imp 155 633
imp 634 6
imp 635 6
all 636
imp 637 6
imp 638 6
all 639
imp 640 6
imp 641 6
all 642
imp 643 6
imp 644 6
imp 60 645
imp 646 6
imp 57 647
imp 37 648
imp 17 649
all 650
all 651
all 652
= 20 268
imp 654 6
all 655
imp 656 6
* 19 4
s 658
= 40 659
imp 660 6
all 661
imp 662 6
* 2 659
+ 664 38
= 79 665
imp 666 6
all 667
imp 668 6
imp 669 6
imp 663 670
imp 671 6
= 20 338
imp 673 6
all 674
imp 675 6
imp 676 119
all 677
all 678
v n7
s 680
+ 681 2
v n18
s 683
* 684 38
s 685
= 682 686
imp 687 6
all 688
imp 689 6
* 2 686
+ 691 680
= 18 692
imp 693 6
all 694
imp 695 6
imp 696 6
imp 690 697
imp 698 6
imp 699 6
imp 679 700
imp 701 6
imp 702 6
imp 78 703
imp 704 6
imp 705 6
all 706
imp 707 6
imp 708 6
all 709
imp 710 6
= 20 269
imp 712 6
all 713
imp 714 6
imp 715 119
all 716
all 717
s 4
s 719
* 720 38
s 721
= 230 722
imp 723 6
all 724
imp 725 6
* 2 722
+ 727 228
= 18 728
imp 729 6
all 730
imp 731 6
imp 732 6
imp 726 733
imp 734 6
imp 735 6
imp 718 736
imp 737 6
imp 738 6
imp 78 739
imp 740 6
imp 741 6
all 742
imp 743 6
imp 744 6
all 745
imp 746 6
= 10 59
imp 748 298
= 156 0
imp 750 6
all 751
imp 752 6
= 40 123
imp 754 6
all 755
imp 756 6
* 0 10
+ 758 2
= 759 123
imp 760 6
imp 757 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 753 766
imp 767 6
imp 749 768
imp 769 6
= 682 680
imp 771 6
all 772
imp 773 6
imp 774 299
+ 680 2
= 776 680
imp 777 6
all 778
imp 779 6
+ 79 10
= 781 79
= 20 21
imp 783 6
all 784
imp 785 6
imp 786 119
all 787
all 788
* 260 38
s 790
= 125 791
imp 792 6
all 793
imp 794 6
* 2 791
+ 796 123
= 18 797
imp 798 6
all 799
imp 800 6
imp 801 6
imp 795 802
imp 803 6
imp 804 6
imp 789 805
imp 806 6
imp 807 6
imp 78 808
imp 809 6
imp 810 6
all 811
imp 812 6
imp 813 6
all 814
imp 815 6
= 3 791
imp 817 6
all 818
imp 819 6
+ 796 0
= 18 821
imp 822 6
all 823
imp 824 6
imp 825 6
imp 820 826
imp 827 6
imp 828 6
imp 789 829
imp 830 6
imp 831 6
imp 78 832
imp 833 6
imp 834 6
all 835
imp 836 6
imp 837 6
all 838
imp 839 6
* 58 123
= 841 18
imp 842 6
imp 447 843
imp 844 6
imp 845 6
imp 840 846
imp 847 6
imp 848 6
imp 816 849
imp 850 6
imp 851 6
imp 782 852
imp 853 6
imp 854 6
all 855
imp 856 6
imp 857 6
all 858
imp 859 6
imp 860 6
all 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 780 866
imp 867 6
imp 775 868
imp 869 6
* 681 231
s 871
= 40 872
imp 873 6
all 874
imp 875 6
* 2 872
+ 877 38
= 338 878
imp 879 6
all 880
imp 881 6
imp 882 6
imp 876 883
imp 884 6
* 18 38
* 886 2
= 123 887
imp 888 6
imp 885 889
imp 890 6
imp 891 6
imp 870 892
imp 893 6
imp 894 6
imp 770 895
imp 896 6
imp 897 6
imp 747 898
imp 899 6
imp 900 6
imp 711 901
imp 902 6
imp 903 6
all 904
imp 905 6
imp 906 6
all 907
imp 908 6
imp 909 6
all 910
imp 911 6
imp 912 6
all 913
imp 914 6
imp 915 6
all 916
imp 917 6
imp 672 918
imp 657 919
all 920
all 921
* 19 680
s 923
= 40 924
imp 925 6
all 926
imp 927 6
* 2 924
+ 929 38
= 126 930
imp 931 6
all 932
imp 933 6
imp 934 6
imp 928 935
imp 936 6
* 681 322
s 938
= 40 939
imp 940 6
all 941
imp 942 6
* 2 939
+ 944 38
= 683 945
imp 946 6
all 947
imp 948 6
imp 949 6
imp 943 950
imp 951 6
imp 952 889
imp 953 6
imp 954 6
imp 870 955
imp 956 6
imp 957 6
imp 770 958
imp 959 6
imp 960 6
imp 747 961
imp 962 6
imp 963 6
imp 711 964
imp 965 6
imp 966 6
all 967
imp 968 6
imp 969 6
all 970
imp 971 6
imp 972 6
all 973
imp 974 6
imp 975 6
all 976
imp 977 6
imp 978 6
all 979
imp 980 6
imp 937 981
imp 657 982
all 983
all 984
= 20 41
imp 986 6
all 987
imp 988 6
imp 989 119
all 990
all 991
* 269 38
s 993
= 125 994
imp 995 6
all 996
imp 997 6
* 2 994
+ 999 123
= 18 1000
imp 1001 6
all 1002
imp 1003 6
imp 1004 6
imp 998 1005
imp 1006 6
imp 1007 6
imp 992 1008
imp 1009 6
imp 1010 6
imp 78 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
s 229
* 1020 38
s 1021
= 3 1022
imp 1023 6
all 1024
imp 1025 6
* 2 1022
+ 1027 0
= 18 1028
imp 1029 6
all 1030
imp 1031 6
imp 1032 6
imp 1026 1033
imp 1034 6
= 40 681
imp 1036 6
all 1037
imp 1038 6
* 124 48
s 1040
= 20 1041
imp 1042 6
all 1043
imp 1044 6
* 2 1041
+ 1046 18
= 21 1047
imp 1048 6
all 1049
imp 1050 6
imp 1051 6
imp 1045 1052
imp 1053 6
+ 270 2
= 1055 123
imp 1056 6
all 1057
imp 1058 6
imp 1059 330
+ 123 2
= 1061 269
imp 1062 6
all 1063
imp 1064 6
+ 126 10
s 48
= 1066 1067
= 20 232
imp 1069 6
all 1070
imp 1071 6
imp 1072 119
all 1073
all 1074
* 324 38
s 1076
= 125 1077
imp 1078 6
all 1079
imp 1080 6
* 2 1077
+ 1082 123
= 18 1083
imp 1084 6
all 1085
imp 1086 6
imp 1087 6
imp 1081 1088
imp 1089 6
imp 1090 6
imp 1075 1091
imp 1092 6
imp 1093 6
imp 78 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
= 3 994
imp 1103 6
all 1104
imp 1105 6
+ 999 0
= 18 1107
imp 1108 6
all 1109
imp 1110 6
imp 1111 6
imp 1106 1112
imp 1113 6
imp 1114 6
imp 992 1115
imp 1116 6
imp 1117 6
imp 78 1118
imp 1119 6
imp 1120 6
all 1121
imp 1122 6
imp 1123 6
all 1124
imp 1125 6
imp 1126 453
imp 1127 6
imp 1128 6
imp 1102 1129
imp 1130 6
imp 1131 6
imp 1068 1132
imp 1133 6
imp 1134 6
all 1135
imp 1136 6
imp 1137 6
all 1138
imp 1139 6
imp 1140 6
all 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1065 1146
imp 1147 6
imp 1060 1148
imp 1149 6
= 18 58
imp 1151 6
imp 1150 1152
imp 1153 6
imp 1154 6
imp 1054 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
imp 1163 536
imp 1164 6
imp 1165 6
imp 202 1166
imp 1167 6
imp 1168 6
all 1169
imp 1170 6
imp 1171 6
all 1172
imp 1173 6
imp 1039 1174
all 1175
imp 1176 6
imp 1035 1177
imp 1178 6
imp 1179 6
imp 168 1180
imp 1181 6
imp 1182 6
all 1183
imp 1184 6
imp 1185 6
all 1186
imp 1187 6
= 12 1022
imp 1189 6
all 1190
imp 1191 6
+ 1027 10
= 18 1193
imp 1194 6
all 1195
imp 1196 6
imp 1197 6
imp 1192 1198
imp 1199 6
* 124 13
s 1201
= 20 1202
imp 1203 6
all 1204
imp 1205 6
* 2 1202
+ 1207 18
= 41 1208
imp 1209 6
all 1210
imp 1211 6
imp 1212 6
imp 1206 1213
imp 1214 6
imp 1215 1155
imp 1216 6
imp 1217 6
all 1218
imp 1219 6
imp 1220 6
all 1221
imp 1222 6
imp 1223 536
imp 1224 6
imp 1225 6
imp 202 1226
imp 1227 6
imp 1228 6
all 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1039 1234
all 1235
imp 1236 6
imp 1200 1237
imp 1238 6
imp 1239 6
imp 168 1240
imp 1241 6
imp 1242 6
all 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
* 11 18
+ 2 1249
= 38 1250
imp 1248 1251
imp 1188 1252
imp 1019 1253
imp 985 1254
imp 922 1255
imp 653 1256
imp 9 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulUniformConvolutionStepLinked.target = (.imp Peanlib.FaulUniformSumEqFormal.fullTarget (.imp Peanlib.FaulWeightedConvolutionFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulUniformSumEqFormal.fullTarget (.imp Peanlib.FaulWeightedConvolutionFormal.fullTarget fullTarget)) := terminalExact ▸ FaulUniformConvolutionStepLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulUniformSumEqFormal.fullTarget)
    Peanlib.FaulUniformSumEqFormal.fullPA.2.1 h0 Peanlib.FaulUniformSumEqFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulWeightedConvolutionFormal.fullTarget)
    Peanlib.FaulWeightedConvolutionFormal.fullPA.2.1 h1 Peanlib.FaulWeightedConvolutionFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulUniformConvolutionStepFormal
#print axioms Peanlib.FaulUniformConvolutionStepFormal.fullTargetExact
#print axioms Peanlib.FaulUniformConvolutionStepFormal.fullDerivation
#print axioms Peanlib.FaulUniformConvolutionStepFormal.fullPA
#print axioms Peanlib.FaulUniformConvolutionStepFormal.exportedNegative
