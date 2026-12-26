import Peanis.Sharing
namespace SecondOriginalData
set_option maxRecDepth 65536
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
+ 0 1
v n1
+ 2 3
+ 3 1
+ 5 0
= 4 6
all 7
all 8
all 9"
def certificate : Peanis.Proof :=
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
v n3
+ 25 5
+ 26 17
= 27 1
+ 5 17
+ 1 29
+ 8 17
+ 18 25
= 1 32
= 32 1
+ 13 17
+ 29 1
+ 17 1
+ 5 37
= 36 38
hyp
spec 23 1 40
spec 22 5 41
spec 39 17 42
+ 1 25
= 32 44
+ 1 17
= 37 46
spec 15 5 40
spec 47 1 48
refl 31
law 50
subst 45 8 13 49 51
subst 34 35 30 43 52
subst 33 31 30 53 51
+ 46 5
+ 5 25
+ 56 17
= 57 1
+ 1 18
+ 25 17
+ 5 60
= 61 8
+ 25 1
= 63 44
spec 15 17 40
spec 64 5 65
refl 59
law 67
subst 62 18 29 66 68
+ 56 1
+ 5 63
= 70 71
spec 22 17 41
spec 72 5 73
subst 58 59 30 69 74
= 27 46
spec 64 1 65
+ 37 5
refl 78
law 79
subst 76 37 46 77 80
subst 28 55 30 75 81
subst 28 30 31 54 82
gen 83
gen 84
gen 85
intro 86
s 1
+ 18 88
+ 5 88
+ 17 90
= 89 91
imp 21 92
all 93
+ 8 0
+ 1 0
+ 5 96
= 95 97
ind 21
+ 18 0
= 100 1
= 18 37
+ 5 0
= 1 103
add0 1
law 105
refl 96
law 107
subst 104 96 1 106 108
refl 8
law 110
subst 102 1 96 109 111
add0 8
law 113
subst 101 8 97 112 114
mp 98 99 115
+ 60 6
= 117 1
s 19
+ 60 5
s 120
= 121 1
s 20
+ 25 18
s 124
= 125 1
+ 17 9
s 18
+ 25 128
= 129 63
+ 17 6
= 1 131
addS 5 1
law 133
refl 90
law 135
subst 132 90 9 134 136
refl 127
law 138
subst 130 9 90 137 139
= 1 129
addS 17 8
law 142
subst 141 127 123 143 139
subst 126 127 91 140 144
= 121 88
refl 119
law 147
subst 146 19 20 40 148
subst 122 123 91 145 149
addS 18 1
law 151
subst 118 119 91 150 152
intro 153
gen 154
mp 94 116 155
gen 156
gen 157
mp 24 87 158
intro 159
+ 88 5
= 90 161
imp 14 162
all 163
= 96 2
ind 14
= 103 1
+ 0 5
= 1 168
spec 3 1 40
refl 2
law 171
subst 169 2 1 170 172
subst 167 1 2 173 106
mp 165 166 174
= 131 1
= 128 1
s 13
+ 6 17
= 1 179
spec 11 1 40
spec 10 5 181
refl 161
law 183
subst 180 161 178 182 184
= 128 88
refl 9
law 187
subst 186 8 13 40 188
subst 177 178 161 185 189
subst 176 9 161 190 134
intro 191
gen 192
mp 164 175 193
gen 194
mp 16 160 195
intro 196
+ 6 88
s 90
= 198 199
imp 10 200
all 201
+ 88 0
s 96
= 203 204
ind 10
+ 6 0
= 207 1
= 6 88
refl 88
law 210
subst 209 1 96 109 211
add0 88
law 213
subst 208 88 204 212 214
mp 205 206 215
s 17
+ 217 6
= 218 1
s 7
+ 217 5
s 221
= 222 1
s 9
s 128
= 225 88
refl 224
law 227
subst 226 9 90 137 228
= 222 88
refl 220
law 231
subst 230 7 9 40 232
subst 223 224 199 229 233
addS 6 1
law 235
subst 219 220 199 234 236
intro 237
gen 238
mp 202 216 239
gen 240
mp 12 197 241
intro 242
+ 0 88
= 244 88
imp 3 245
all 246
+ 0 0
= 248 0
ind 3
add0 0
law 251
mp 249 250 252
+ 0 6
= 254 1
s 2
s 168
= 257 88
refl 256
law 259
subst 258 2 1 40 260
addS 0 1
law 262
subst 255 256 88 261 263
intro 264
gen 265
mp 247 253 266
mp 4 243 267"
end SecondOriginalData
