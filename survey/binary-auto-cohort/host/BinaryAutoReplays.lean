import IntMoreReplays

namespace Replay_binary_auto_2bc746722670b31a
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
s 2
= 3 4
all 5"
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
= 1 6
s 1
s 0
+ 19 1
= 6 1
+ 1 19
hyp
spec 15 1 23
spec 14 19 24
+ 5 19
= 1 26
= 26 1
+ 1 0
s 29
+ 5 0
s 31
= 32 18
add0 1
law 34
refl 30
law 36
subst 33 29 1 35 37
addS 1 0
law 39
subst 28 30 18 38 40
refl 22
law 42
subst 27 22 18 41 43
subst 21 22 20 25 44
refl 18
law 46
subst 17 18 20 45 47
gen 48
intro 49
+ 5 18
+ 18 5
= 51 52
imp 14 53
all 54
= 29 2
ind 14
= 31 1
+ 0 5
= 1 59
spec 3 1 23
refl 2
law 62
subst 60 2 1 61 63
subst 58 1 2 64 35
mp 56 57 65
v n2
+ 67 6
= 68 1
+ 67 5
s 70
= 71 1
s 13
+ 6 67
= 1 74
spec 11 1 23
spec 10 5 76
refl 52
law 78
subst 75 52 73 77 79
= 71 18
refl 9
law 82
subst 81 8 13 23 83
subst 72 73 52 80 84
addS 5 1
law 86
subst 69 9 52 85 87
intro 88
gen 89
mp 55 66 90
gen 91
mp 16 50 92
intro 93
+ 6 18
s 51
= 95 96
imp 10 97
all 98
+ 18 0
= 100 30
ind 10
+ 6 0
= 103 1
= 6 18
= 1 31
refl 29
law 107
subst 106 29 1 35 108
subst 105 1 29 109 47
add0 18
law 111
subst 104 18 30 110 112
mp 101 102 113
s 67
+ 115 6
= 116 1
s 7
+ 115 5
s 119
= 120 1
s 9
s 71
= 123 18
= 1 68
refl 51
law 126
subst 125 51 9 87 127
refl 122
law 129
subst 124 9 51 128 130
= 120 18
refl 118
law 133
subst 132 7 9 23 134
subst 121 122 96 131 135
addS 6 1
law 137
subst 117 118 96 136 138
intro 139
gen 140
mp 99 114 141
gen 142
mp 12 94 143
intro 144
+ 0 18
= 146 18
imp 3 147
all 148
+ 0 0
= 150 0
ind 3
add0 0
law 153
mp 151 152 154
+ 0 6
= 156 1
s 2
s 59
= 159 18
refl 158
law 161
subst 160 2 1 23 162
addS 0 1
law 164
subst 157 158 18 163 165
intro 166
gen 167
mp 149 155 168
mp 4 145 169"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ n0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ n0))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_2bc746722670b31a


namespace Replay_binary_auto_2ce2c198ec3bfe60
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
add0 0
law 1
gen 2"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((n0 + 0) = n0)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((n0 + 0) = n0)) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_2ce2c198ec3bfe60


namespace Replay_binary_auto_3602e19d0f11d31c
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
+ 0 0
= 1 1
all 2"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
+ 0 0
refl 1
law 2
gen 3"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((n0 + n0) = (n0 + n0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((n0 + n0) = (n0 + n0))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_3602e19d0f11d31c


namespace Replay_binary_auto_36d2b4d44efeaf70
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
= 0 0
all 1"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
refl 0
law 1
gen 2"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (n0 = n0)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (n0 = n0)) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_36d2b4d44efeaf70


namespace Replay_binary_auto_3bba2e21c92efea2
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
+ 0 0
z
s 2
+ 1 3
s 4
s 0
+ 6 6
= 5 7
all 8"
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
+ 5 25
= 20 26
all 27
all 28
all 29
+ 5 5
s 0
+ 31 32
s 33
= 34 1
+ 1 1
+ 32 36
+ 32 37
s 1
+ 39 39
+ 6 6
= 1 41
= 41 1
+ 32 1
+ 44 44
+ 32 5
+ 46 46
= 47 1
+ 1 44
+ 32 49
+ 5 46
+ 32 51
= 52 44
+ 5 44
+ 32 8
= 54 55
hyp
spec 29 1 57
spec 28 32 58
spec 56 1 59
refl 50
law 61
subst 53 49 37 60 62
+ 46 1
= 64 55
all 65
spec 23 32 57
spec 66 1 67
spec 65 44 68
subst 48 50 38 63 69
+ 44 39
+ 46 6
= 72 64
= 6 1
+ 1 32
spec 15 1 57
spec 14 32 76
+ 5 32
= 1 78
= 78 1
+ 1 0
s 81
+ 5 0
s 83
= 84 39
add0 1
law 86
refl 82
law 88
subst 85 81 1 87 89
addS 1 0
law 91
subst 80 82 39 90 92
refl 75
law 94
subst 79 75 39 93 95
subst 74 75 44 77 96
refl 71
law 98
subst 73 39 44 97 99
+ 1 6
= 41 101
refl 40
law 103
subst 102 39 44 97 104
subst 43 71 45 100 105
subst 43 45 38 70 106
subst 42 40 38 107 104
+ 37 32
+ 32 31
+ 110 32
= 111 1
+ 36 32
+ 32 113
+ 32 33
= 115 44
= 33 1
+ 1 75
+ 5 78
= 119 8
refl 118
law 121
subst 120 75 44 77 122
+ 31 1
+ 5 8
= 124 125
spec 23 1 57
spec 22 1 127
spec 126 32 128
subst 117 118 49 123 129
subst 117 49 37 60 130
refl 114
law 132
subst 116 113 37 131 133
+ 110 1
+ 32 124
= 135 136
spec 66 36 67
spec 137 32 138
subst 112 114 38 134 139
s 37
= 1 111
+ 37 0
s 143
+ 110 0
s 145
= 146 39
add0 37
law 148
refl 144
law 150
subst 147 143 37 149 151
addS 37 0
law 153
subst 112 144 141 152 154
refl 109
law 156
subst 142 109 141 155 157
= 34 39
s 113
refl 160
law 161
subst 159 113 37 131 162
subst 35 141 109 158 163
subst 35 109 38 140 164
subst 35 38 40 108 165
gen 166
intro 167
v n3
+ 169 18
= 170 1
+ 169 17
+ 172 5
= 173 1
+ 5 17
+ 175 1
+ 17 169
+ 177 1
+ 169 1
+ 17 179
= 178 180
+ 169 5
+ 182 1
+ 169 8
= 183 184
all 185
spec 23 5 57
spec 186 17 187
spec 181 1 188
= 173 13
+ 1 169
= 179 191
spec 15 17 57
spec 192 5 193
refl 19
law 195
subst 190 18 175 194 196
subst 174 176 26 189 197
= 1 173
+ 172 1
+ 169 25
= 200 201
v n4
+ 203 5
+ 204 1
+ 203 8
= 205 206
all 207
spec 23 17 57
spec 208 5 209
spec 202 1 210
subst 199 19 20 211 196
subst 171 19 26 198 212
gen 213
gen 214
gen 215
mp 30 168 216
intro 217
+ 18 39
+ 5 39
+ 17 220
= 219 221
imp 21 222
all 223
+ 8 0
+ 5 81
= 225 226
ind 21
+ 18 0
= 229 1
= 18 25
= 1 83
refl 81
law 233
subst 232 81 1 87 234
refl 8
law 236
subst 231 1 81 235 237
add0 8
law 239
subst 230 8 226 238 240
mp 227 228 241
+ 172 6
= 243 1
s 19
s 173
= 246 1
s 20
s 170
= 249 1
+ 17 9
s 18
+ 169 252
= 253 179
+ 17 6
= 1 255
addS 5 1
law 257
refl 220
law 259
subst 256 220 9 258 260
refl 251
law 262
subst 254 9 220 261 263
= 1 253
addS 17 8
law 266
subst 265 251 248 267 263
subst 250 251 221 264 268
= 246 39
refl 245
law 271
subst 270 19 20 57 272
subst 247 248 221 269 273
addS 18 1
law 275
subst 244 245 221 274 276
intro 277
gen 278
mp 224 242 279
gen 280
gen 281
mp 24 218 282
intro 283
+ 39 5
= 220 285
imp 14 286
all 287
= 81 2
ind 14
= 83 1
+ 0 5
= 1 292
spec 3 1 57
refl 2
law 295
subst 293 2 1 294 296
subst 291 1 2 297 87
mp 289 290 298
= 255 1
= 252 1
s 13
+ 6 17
= 1 303
spec 11 1 57
spec 10 5 305
refl 285
law 307
subst 304 285 302 306 308
= 252 39
refl 9
law 311
subst 310 8 13 57 312
subst 301 302 285 309 313
subst 300 9 285 314 258
intro 315
gen 316
mp 288 299 317
gen 318
mp 16 284 319
intro 320
+ 6 39
s 220
= 322 323
imp 10 324
all 325
+ 39 0
= 327 82
ind 10
+ 6 0
= 330 1
= 6 39
refl 39
law 333
subst 332 1 81 235 334
add0 39
law 336
subst 331 39 82 335 337
mp 328 329 338
s 17
+ 340 6
= 341 1
s 7
+ 340 5
s 344
= 345 1
s 9
s 252
= 348 39
refl 347
law 350
subst 349 9 220 261 351
= 345 39
refl 343
law 354
subst 353 7 9 57 355
subst 346 347 323 352 356
addS 6 1
law 358
subst 342 343 323 357 359
intro 360
gen 361
mp 326 339 362
gen 363
mp 12 321 364
intro 365
+ 0 39
= 367 39
imp 3 368
all 369
+ 0 0
= 371 0
ind 3
add0 0
law 374
mp 372 373 375
+ 0 6
= 377 1
s 2
s 292
= 380 39
refl 379
law 382
subst 381 2 1 57 383
addS 0 1
law 385
subst 378 379 39 384 386
intro 387
gen 388
mp 370 376 389
mp 4 366 390"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((Nat.succ ((n0 + n0) + (Nat.succ 0))) = ((Nat.succ n0) + (Nat.succ n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((Nat.succ ((n0 + n0) + (Nat.succ 0))) = ((Nat.succ n0) + (Nat.succ n0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_3bba2e21c92efea2


namespace Replay_binary_auto_562972cb825456ac
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
s 1
+ 0 2
s 0
= 3 4
all 5"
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
s 0
+ 5 17
= 18 1
+ 17 1
s 1
= 1 6
= 6 1
+ 1 17
hyp
spec 15 1 25
spec 14 17 26
= 1 18
+ 1 0
s 29
+ 5 0
s 31
= 32 21
add0 1
law 34
refl 30
law 36
subst 33 29 1 35 37
addS 1 0
law 39
subst 19 30 21 38 40
refl 24
law 42
subst 28 24 21 41 43
subst 23 24 20 27 44
refl 21
law 46
subst 22 21 20 45 47
subst 19 20 21 48 27
gen 49
intro 50
+ 5 21
+ 21 5
= 52 53
imp 14 54
all 55
= 29 2
ind 14
= 31 1
+ 0 5
= 1 60
spec 3 1 25
refl 2
law 63
subst 61 2 1 62 64
subst 59 1 2 65 35
mp 57 58 66
v n2
+ 68 6
= 69 1
+ 68 5
s 71
= 72 1
s 13
+ 6 68
= 1 75
spec 11 1 25
spec 10 5 77
refl 53
law 79
subst 76 53 74 78 80
= 72 21
refl 9
law 83
subst 82 8 13 25 84
subst 73 74 53 81 85
addS 5 1
law 87
subst 70 9 53 86 88
intro 89
gen 90
mp 56 67 91
gen 92
mp 16 51 93
intro 94
+ 6 21
s 52
= 96 97
imp 10 98
all 99
+ 21 0
= 101 30
ind 10
+ 6 0
= 104 1
= 6 21
= 1 31
refl 29
law 108
subst 107 29 1 35 109
subst 106 1 29 110 47
add0 21
law 112
subst 105 21 30 111 113
mp 102 103 114
s 68
+ 116 6
= 117 1
s 7
+ 116 5
s 120
= 121 1
s 9
s 72
= 124 21
= 1 69
refl 52
law 127
subst 126 52 9 88 128
refl 123
law 130
subst 125 9 52 129 131
= 121 21
refl 119
law 134
subst 133 7 9 25 135
subst 122 123 97 132 136
addS 6 1
law 138
subst 118 119 97 137 139
intro 140
gen 141
mp 100 115 142
gen 143
mp 12 95 144
intro 145
+ 0 21
= 147 21
imp 3 148
all 149
+ 0 0
= 151 0
ind 3
add0 0
law 154
mp 152 153 155
+ 0 6
= 157 1
s 2
s 60
= 160 21
refl 159
law 162
subst 161 2 1 25 163
addS 0 1
law 165
subst 158 159 21 164 166
intro 167
gen 168
mp 150 156 169
mp 4 146 170"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((n0 + (Nat.succ 0)) = (Nat.succ n0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((n0 + (Nat.succ 0)) = (Nat.succ n0))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_562972cb825456ac


namespace Replay_binary_auto_66ca3322f70f0f5e
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
hyp
spec 3 1 5
gen 6
intro 7
s 1
+ 0 9
= 10 9
imp 3 11
all 12
+ 0 0
= 14 0
ind 3
add0 0
law 17
mp 15 16 18
v n1
s 20
+ 0 21
= 22 1
s 2
+ 0 20
s 25
= 26 9
refl 24
law 28
subst 27 2 1 5 29
addS 0 1
law 31
subst 23 24 9 30 32
intro 33
gen 34
mp 13 19 35
mp 4 8 36"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((0 + n0) = n0)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((0 + n0) = n0)) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_66ca3322f70f0f5e


namespace Replay_binary_auto_7f97a0bd183933c5
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
+ 0 0
z
s 2
+ 1 3
= 4 4
all 5"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
+ 0 0
z
s 2
+ 1 3
refl 4
law 5
gen 6"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 + n0) + (Nat.succ 0)) = ((n0 + n0) + (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (((n0 + n0) + (Nat.succ 0)) = ((n0 + n0) + (Nat.succ 0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_7f97a0bd183933c5


namespace Replay_binary_auto_848006c9ffc57df3
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 0 0
z
s 11
+ 10 12
s 13
+ 14 2
+ 4 4
= 15 16
imp 17 6
all 18
imp 19 6
imp 9 20
all 21
all 22"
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
s 17
+ 67 1
= 68 5
bot
imp 69 70
all 71
hyp
v n3
+ 74 74
+ 75 39
s 76
+ 77 1
+ 17 17
= 78 79
imp 80 70
all 81
imp 82 70
v n4
+ 84 84
+ 85 39
s 86
+ 87 1
+ 5 5
= 88 89
imp 90 70
all 91
imp 92 70
= 1 17
s 74
+ 95 5
= 1 96
refl 68
law 98
subst 97 68 5 73 99
refl 5
law 101
subst 94 5 68 100 102
+ 79 39
s 104
s 39
* 106 1
+ 105 107
+ 68 68
= 108 109
+ 96 96
= 78 111
imp 112 70
spec 113 107 73
* 106 5
+ 77 115
= 116 1
+ 1 79
+ 1 118
+ 39 119
+ 39 120
= 1 111
= 111 1
+ 1 17
+ 39 124
+ 125 125
+ 5 74
+ 39 127
+ 128 128
= 129 1
+ 124 125
+ 39 131
+ 127 128
+ 39 133
+ 39 1
= 134 135
= 133 1
+ 39 118
+ 1 138
+ 5 135
+ 39 8
= 140 141
spec 34 1 73
spec 33 39 143
spec 142 118 144
+ 17 125
+ 1 146
+ 74 128
+ 5 148
= 149 8
= 148 1
+ 17 124
+ 39 152
+ 74 127
+ 39 154
= 155 135
+ 74 8
+ 74 1
+ 5 158
= 157 159
+ 84 8
+ 84 1
+ 5 162
= 161 163
all 164
spec 34 17 73
spec 165 1 166
spec 160 17 167
refl 153
law 169
subst 156 152 118 168 170
+ 74 135
+ 39 158
= 172 173
spec 165 39 166
spec 174 124 175
subst 151 153 138 171 176
refl 147
law 178
subst 150 146 138 177 179
+ 127 1
= 181 159
spec 23 1 73
spec 22 17 183
spec 182 125 184
subst 137 147 139 180 185
subst 137 139 120 145 186
refl 132
law 188
subst 136 131 120 187 189
+ 128 1
+ 39 181
= 191 192
+ 39 5
+ 194 1
= 195 141
all 196
spec 23 39 73
spec 197 124 198
spec 193 125 199
subst 130 132 121 190 200
+ 125 68
+ 128 96
= 203 191
= 96 1
+ 39 17
+ 206 1
+ 39 74
+ 208 5
= 209 1
+ 39 25
+ 74 5
+ 39 212
= 213 135
+ 1 74
= 158 215
spec 15 17 73
spec 216 1 217
refl 211
law 219
subst 214 25 124 218 220
+ 208 1
= 222 173
spec 197 17 198
spec 223 1 224
subst 210 211 125 221 225
= 96 13
= 95 1
+ 17 39
spec 216 39 217
+ 74 39
= 1 231
= 231 1
+ 17 0
s 234
+ 74 0
s 236
s 1
= 237 238
add0 17
law 240
refl 235
law 242
subst 239 234 17 241 243
addS 17 0
law 245
subst 233 235 67 244 246
refl 229
law 248
subst 232 229 67 247 249
subst 228 229 206 230 250
subst 227 67 206 251 99
subst 205 207 125 226 252
refl 202
law 254
subst 204 68 125 253 255
+ 1 96
= 111 257
refl 109
law 259
subst 258 68 125 253 260
subst 123 202 126 256 261
subst 123 126 121 201 262
subst 122 109 121 263 260
+ 39 79
+ 39 265
+ 1 1
+ 266 267
+ 39 75
+ 39 269
+ 270 89
= 271 1
+ 265 267
+ 39 273
+ 269 89
+ 39 275
= 276 135
= 275 1
+ 79 267
+ 39 279
+ 75 89
+ 39 281
= 282 135
= 281 1
+ 1 124
+ 17 285
+ 5 127
+ 74 287
= 288 1
+ 1 152
+ 5 154
= 291 8
refl 290
law 293
subst 292 152 118 168 294
spec 160 124 167
subst 289 290 119 295 296
+ 17 267
+ 17 298
+ 74 89
+ 74 300
= 301 158
= 300 1
+ 1 25
+ 5 212
= 305 8
refl 304
law 307
subst 306 25 124 218 308
spec 160 1 167
subst 303 304 285 309 310
refl 299
law 312
subst 302 298 285 311 313
+ 75 1
+ 74 158
= 315 316
+ 84 5
+ 318 1
= 319 161
all 320
spec 23 17 73
spec 321 17 322
spec 317 267 323
subst 284 299 286 314 324
subst 284 286 119 297 325
refl 280
law 327
subst 283 279 119 326 328
+ 269 1
+ 39 315
= 330 331
spec 197 79 198
spec 332 267 333
subst 278 280 120 329 334
refl 274
law 336
subst 277 273 120 335 337
+ 270 1
+ 39 330
= 339 340
spec 197 265 198
spec 341 267 342
subst 272 274 121 338 343
+ 266 107
+ 270 115
= 346 339
= 115 1
+ 39 39
* 349 1
* 349 5
= 351 1
+ 40 40
* 39 5
+ 354 354
= 355 1
+ 1 40
+ 5 354
= 358 8
spec 41 1 73
refl 357
law 361
subst 359 40 1 360 362
+ 1 354
= 355 364
refl 353
law 366
subst 365 40 1 360 367
subst 356 357 267 363 368
= 350 353
* 194 1
+ 40 44
= 371 372
all 373
spec 65 39 73
spec 374 39 375
spec 370 1 376
subst 352 353 267 369 377
= 115 49
= 1 349
= 349 1
+ 39 0
s 382
= 383 238
add0 39
law 385
refl 383
law 387
subst 384 382 39 386 388
addS 39 0
law 390
subst 381 383 106 389 391
refl 349
law 393
subst 380 349 106 392 394
refl 107
law 396
subst 379 106 349 395 397
subst 348 350 267 378 398
refl 345
law 400
subst 347 107 267 399 401
+ 1 115
= 116 403
= 77 1
+ 265 39
+ 269 39
= 407 1
+ 39 104
+ 39 76
= 410 135
= 76 1
+ 17 206
spec 174 17 175
+ 17 229
+ 74 231
= 416 158
refl 415
law 418
subst 417 229 206 230 419
spec 317 39 323
subst 412 415 413 420 421
subst 412 413 265 414 422
refl 409
law 424
subst 411 104 265 423 425
spec 332 39 333
subst 408 409 266 426 427
s 265
= 1 407
+ 265 0
s 431
+ 269 0
s 433
= 434 238
add0 265
law 436
refl 432
law 438
subst 435 431 265 437 439
addS 265 0
law 441
subst 408 432 429 440 442
refl 406
law 444
subst 430 406 429 443 445
= 77 238
refl 105
law 448
subst 447 104 265 423 449
subst 405 429 406 446 450
subst 405 406 266 428 451
refl 108
law 453
subst 404 105 266 452 454
subst 117 345 268 402 455
subst 117 268 121 344 456
subst 117 121 109 264 457
mp 110 114 458
intro 459
subst 93 68 5 103 460
mp 83 73 461
intro 462
gen 463
mp 72 73 464
intro 465
dne 466
intro 467
gen 468
gen 469
intro 470
+ 74 17
* 472 5
= 473 1
* 1 18
* 5 472
= 476 1
* 1 17
+ 478 49
* 5 74
* 5 17
+ 480 481
= 482 1
+ 55 49
* 74 5
+ 485 481
+ 485 1
= 486 487
spec 51 1 73
spec 50 5 489
refl 484
law 491
subst 488 49 44 490 492
+ 1 481
= 482 494
spec 50 17 489
refl 479
law 497
subst 495 478 55 496 498
subst 483 484 62 493 499
* 5 158
+ 480 44
= 501 502
spec 59 1 73
spec 58 17 504
spec 503 5 505
subst 477 479 62 500 506
* 472 1
* 1 472
= 508 509
spec 51 18 73
spec 510 1 511
subst 474 475 62 507 512
gen 513
gen 514
gen 515
mp 66 471 516
intro 517
+ 5 238
* 17 519
* 17 238
+ 54 521
= 520 522
imp 57 523
all 524
+ 1 0
* 5 526
* 5 0
+ 44 528
= 527 529
ind 57
+ 5 0
* 17 532
= 533 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 537 538
* 17 0
= 1 540
mul0 5
law 542
refl 528
law 544
subst 541 528 0 543 545
refl 536
law 547
subst 539 0 528 546 548
= 1 537
add0 44
law 551
subst 550 536 44 552 548
subst 535 536 529 549 553
= 533 55
add0 1
law 556
refl 527
law 558
subst 555 526 1 557 559
subst 534 44 529 554 560
mp 530 531 561
+ 17 6
* 74 563
= 564 1
* 17 9
s 18
* 74 567
= 568 1
+ 53 17
* 74 18
+ 571 74
= 572 1
+ 56 17
* 74 17
+ 575 485
+ 576 74
= 577 1
+ 55 17
+ 54 579
+ 485 74
+ 575 581
+ 575 1
= 582 583
* 74 6
= 1 585
mulS 17 1
law 587
refl 521
law 589
subst 586 521 579 588 590
refl 580
law 592
subst 584 579 521 591 593
+ 576 1
+ 575 487
= 595 596
* 84 74
+ 598 5
+ 599 1
+ 598 8
= 600 601
all 602
spec 23 54 73
spec 603 55 604
spec 597 17 605
subst 578 580 522 594 606
= 572 215
refl 570
law 609
subst 608 53 56 73 610
subst 573 574 522 607 611
mulS 17 8
law 613
subst 569 570 522 612 614
* 74 1
= 564 616
addS 5 1
law 618
refl 520
law 620
subst 617 519 9 619 621
subst 565 566 522 615 622
intro 623
gen 624
mp 525 562 625
gen 626
gen 627
mp 60 518 628
intro 629
* 5 238
* 238 5
= 631 632
imp 50 633
all 634
* 1 0
= 636 36
ind 50
= 528 1
* 0 5
= 1 640
spec 37 1 73
refl 36
law 643
subst 641 36 0 642 644
mul0 1
law 646
subst 639 0 36 645 647
mp 637 638 648
* 17 6
= 650 1
+ 44 5
+ 54 17
= 653 1
+ 49 5
* 6 17
= 1 656
spec 47 1 73
spec 46 5 658
refl 632
law 660
subst 657 632 655 659 661
= 653 124
refl 652
law 664
subst 663 44 49 73 665
subst 654 655 632 662 666
mulS 5 1
law 668
subst 651 652 632 667 669
intro 670
gen 671
mp 635 649 672
gen 673
mp 52 630 674
intro 675
* 6 238
+ 631 238
= 677 678
imp 46 679
all 680
* 238 0
+ 636 0
= 682 683
ind 46
* 6 0
= 686 1
= 0 1
+ 528 0
= 1 689
add0 636
law 691
refl 683
law 693
subst 690 683 636 692 694
= 1 528
refl 636
law 697
subst 696 636 0 647 698
subst 688 636 683 695 699
mul0 238
law 701
subst 687 0 683 700 702
mp 684 685 703
* 67 6
= 705 1
+ 43 6
* 67 5
+ 708 67
= 709 1
+ 45 6
+ 54 5
+ 712 67
= 713 1
+ 45 5
s 715
+ 712 17
s 717
= 718 1
+ 652 1
s 720
+ 653 5
s 722
= 723 1
+ 652 238
+ 653 6
+ 1 6
= 726 727
= 1 650
refl 631
law 730
subst 729 631 652 669 731
refl 725
law 733
subst 728 652 631 732 734
= 1 726
addS 652 1
law 737
subst 736 725 721 738 734
subst 724 725 678 735 739
= 718 238
+ 712 1
+ 538 5
= 742 743
+ 575 5
+ 745 1
+ 583 5
= 746 747
all 748
spec 29 44 73
spec 749 1 750
spec 744 5 751
refl 716
law 753
subst 741 715 720 752 754
subst 719 721 678 740 755
addS 45 5
law 757
subst 714 716 678 756 758
+ 1 67
= 709 760
refl 707
law 762
subst 761 43 45 73 763
subst 710 711 678 759 764
mulS 6 1
law 766
subst 706 707 678 765 767
intro 768
gen 769
mp 681 704 770
gen 771
mp 48 676 772
intro 773
* 39 238
= 775 238
imp 41 776
all 777
* 39 0
= 779 0
ind 41
mul0 39
law 782
mp 780 781 783
* 39 6
= 785 1
+ 40 39
+ 354 39
= 788 1
+ 40 0
s 790
+ 354 0
s 792
= 793 1
s 40
s 354
= 796 238
refl 795
law 798
subst 797 40 1 73 799
= 793 238
add0 40
law 802
refl 791
law 804
subst 801 790 40 803 805
subst 794 795 238 800 806
addS 40 0
law 808
subst 789 791 238 807 809
mulS 39 1
law 811
subst 786 787 238 810 812
intro 813
gen 814
mp 778 784 815
mp 42 774 816
intro 817
* 0 238
= 819 0
imp 37 820
all 821
* 0 0
= 823 0
ind 37
mul0 0
law 826
mp 824 825 827
* 0 6
= 829 1
+ 36 0
+ 640 0
= 832 1
add0 36
law 834
subst 833 36 0 73 835
mulS 0 1
law 837
subst 830 831 0 836 838
intro 839
gen 840
mp 822 828 841
mp 38 818 842
intro 843
+ 74 18
= 845 1
+ 472 5
= 847 1
+ 5 17
+ 849 1
+ 17 74
+ 851 1
+ 17 158
= 852 853
+ 212 1
= 855 157
all 856
spec 23 5 73
spec 857 17 858
spec 854 1 859
= 847 13
spec 216 5 217
refl 19
law 863
subst 861 18 849 862 864
subst 848 850 31 860 865
= 1 847
+ 472 1
+ 74 25
= 868 869
spec 321 5 322
spec 870 1 871
subst 867 19 20 872 864
subst 846 19 31 866 873
gen 874
gen 875
gen 876
mp 35 844 877
intro 878
+ 17 13
+ 212 17
= 1 881
spec 321 1 322
spec 856 5 883
refl 26
law 885
subst 882 26 880 884 886
= 845 158
= 25 124
spec 15 5 73
spec 889 1 890
refl 20
law 892
subst 888 8 13 891 893
subst 846 880 26 887 894
subst 848 20 26 895 872
gen 896
gen 897
gen 898
mp 30 879 899
intro 900
+ 18 238
+ 17 519
= 902 903
imp 21 904
all 905
+ 8 0
+ 5 526
= 907 908
ind 21
+ 18 0
= 911 1
= 18 25
= 1 532
refl 526
law 915
subst 914 526 1 557 916
refl 8
law 918
subst 913 1 526 917 919
add0 8
law 921
subst 912 8 908 920 922
mp 909 910 923
+ 472 6
= 925 1
s 19
s 847
= 928 1
s 20
s 845
= 931 1
+ 17 9
+ 74 567
= 934 158
= 1 563
refl 519
law 937
subst 936 519 9 619 938
refl 933
law 940
subst 935 9 519 939 941
= 1 934
addS 17 8
law 944
subst 943 933 930 945 941
subst 932 933 903 942 946
= 928 238
refl 927
law 949
subst 948 19 20 73 950
subst 929 930 903 947 951
addS 18 1
law 953
subst 926 927 903 952 954
intro 955
gen 956
mp 906 924 957
gen 958
gen 959
mp 24 901 960
intro 961
+ 238 5
= 519 963
imp 14 964
all 965
= 526 2
ind 14
= 532 1
+ 0 5
= 1 970
spec 3 1 73
refl 2
law 973
subst 971 2 1 972 974
subst 969 1 2 975 557
mp 967 968 976
= 563 1
= 567 1
s 13
+ 6 17
= 1 981
spec 11 1 73
spec 10 5 983
refl 963
law 985
subst 982 963 980 984 986
= 567 238
refl 9
law 989
subst 988 8 13 73 990
subst 979 980 963 987 991
subst 978 9 963 992 619
intro 993
gen 994
mp 966 977 995
gen 996
mp 16 962 997
intro 998
+ 6 238
s 519
= 1000 1001
imp 10 1002
all 1003
+ 238 0
s 526
= 1005 1006
ind 10
+ 6 0
= 1009 1
= 6 238
refl 238
law 1012
subst 1011 1 526 917 1013
add0 238
law 1015
subst 1010 238 1006 1014 1016
mp 1007 1008 1017
+ 67 6
= 1019 1
s 7
+ 67 5
s 1022
= 1023 1
s 9
s 567
= 1026 238
refl 1025
law 1028
subst 1027 9 519 939 1029
= 1023 238
refl 1021
law 1032
subst 1031 7 9 73 1033
subst 1024 1025 1001 1030 1034
addS 6 1
law 1036
subst 1020 1021 1001 1035 1037
intro 1038
gen 1039
mp 1004 1018 1040
gen 1041
mp 12 999 1042
intro 1043
+ 0 238
= 1045 238
imp 3 1046
all 1047
+ 0 0
= 1049 0
ind 3
add0 0
law 1052
mp 1050 1051 1053
+ 0 6
= 1055 1
s 2
s 970
= 1058 238
refl 1057
law 1060
subst 1059 2 1 73 1061
addS 0 1
law 1063
subst 1056 1057 238 1062 1064
intro 1065
gen 1066
mp 1048 1054 1067
mp 4 1044 1068"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ ((n0 + n0) + (Nat.succ 0))) + n2) = (n1 + n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ ((n0 + n0) + (Nat.succ 0))) + n2) = (n1 + n1)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_848006c9ffc57df3


namespace Replay_binary_auto_a6e435f85607f205
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
s 1
+ 0 2
+ 0 1
s 4
= 3 5
all 6
all 7"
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
+ 5 25
= 20 26
all 27
all 28
all 29
+ 17 6
= 31 1
s 0
+ 33 13
s 18
= 1 35
= 35 1
+ 13 33
+ 5 17
+ 39 33
= 40 1
+ 33 5
+ 1 42
+ 33 1
+ 5 44
+ 33 8
= 45 46
hyp
spec 29 1 48
spec 28 33 49
spec 47 5 50
+ 5 33
+ 1 52
+ 17 33
+ 5 54
= 55 8
+ 1 17
= 25 57
spec 15 5 48
spec 58 33 59
refl 53
law 61
subst 56 52 42 60 62
+ 39 1
= 64 26
spec 23 1 48
spec 22 5 66
spec 65 33 67
subst 41 53 43 63 68
subst 41 43 34 51 69
s 13
= 1 40
+ 13 0
s 73
+ 39 0
s 75
s 1
= 76 77
add0 13
law 79
refl 74
law 81
subst 78 73 13 80 82
addS 13 0
law 84
subst 41 74 71 83 85
refl 38
law 87
subst 72 38 71 86 88
= 35 77
spec 58 1 59
refl 9
law 92
subst 90 8 13 91 93
subst 37 71 38 89 94
subst 37 38 34 70 95
subst 36 9 34 96 93
+ 17 42
= 98 1
+ 33 18
= 100 44
refl 46
law 102
subst 101 8 13 91 103
+ 17 44
+ 33 25
= 105 106
v n3
+ 108 8
+ 108 1
+ 5 110
= 109 111
all 112
spec 29 5 48
spec 113 33 114
spec 107 1 115
subst 99 46 34 104 116
= 31 25
= 6 1
+ 1 33
spec 15 1 48
spec 14 33 121
= 1 52
= 52 1
+ 1 0
s 125
+ 5 0
s 127
= 128 77
add0 1
law 130
refl 126
law 132
subst 129 125 1 131 133
addS 1 0
law 135
subst 124 126 77 134 136
refl 120
law 138
subst 123 120 77 137 139
subst 119 120 44 122 140
+ 5 77
refl 142
law 143
subst 118 77 44 141 144
subst 32 45 34 117 145
subst 32 34 9 97 146
gen 147
gen 148
intro 149
+ 108 18
= 151 1
+ 108 17
+ 153 5
= 154 1
+ 17 108
+ 156 1
+ 17 110
= 157 158
+ 108 5
+ 160 1
= 161 109
all 162
spec 23 5 48
spec 163 17 164
spec 159 1 165
= 154 13
+ 1 108
= 110 168
spec 15 17 48
spec 169 5 170
refl 19
law 172
subst 167 18 39 171 173
subst 155 64 26 166 174
= 1 154
+ 153 1
+ 108 25
= 177 178
v n4
+ 180 5
+ 181 1
+ 180 8
= 182 183
all 184
spec 23 17 48
spec 185 5 186
spec 179 1 187
subst 176 19 20 188 173
subst 152 19 26 175 189
gen 190
gen 191
gen 192
mp 30 150 193
intro 194
+ 18 77
+ 17 142
= 196 197
imp 21 198
all 199
+ 8 0
+ 5 125
= 201 202
ind 21
+ 18 0
= 205 1
= 18 25
= 1 127
refl 125
law 209
subst 208 125 1 131 210
refl 8
law 212
subst 207 1 125 211 213
add0 8
law 215
subst 206 8 202 214 216
mp 203 204 217
+ 153 6
= 219 1
s 19
s 154
= 222 1
s 20
s 151
= 225 1
+ 17 9
+ 108 35
= 228 110
= 1 31
addS 5 1
law 231
subst 230 142 9 232 144
refl 227
law 234
subst 229 9 142 233 235
= 1 228
addS 17 8
law 238
subst 237 227 224 239 235
subst 226 227 197 236 240
= 222 77
refl 221
law 243
subst 242 19 20 48 244
subst 223 224 197 241 245
addS 18 1
law 247
subst 220 221 197 246 248
intro 249
gen 250
mp 200 218 251
gen 252
gen 253
mp 24 195 254
intro 255
+ 77 5
= 142 257
imp 14 258
all 259
= 125 2
ind 14
= 127 1
+ 0 5
= 1 264
spec 3 1 48
refl 2
law 267
subst 265 2 1 266 268
subst 263 1 2 269 131
mp 261 262 270
+ 6 17
= 1 272
spec 11 1 48
spec 10 5 274
refl 257
law 276
subst 273 257 71 275 277
subst 90 8 13 48 93
subst 37 71 257 278 279
subst 32 9 257 280 232
intro 281
gen 282
mp 260 271 283
gen 284
mp 16 256 285
intro 286
+ 6 77
s 142
= 288 289
imp 10 290
all 291
+ 77 0
= 293 126
ind 10
+ 6 0
= 296 1
= 6 77
refl 77
law 299
subst 298 1 125 211 300
add0 77
law 302
subst 297 77 126 301 303
mp 294 295 304
s 17
+ 306 6
= 307 1
s 7
+ 306 5
s 310
= 311 1
s 9
s 35
= 314 77
refl 313
law 316
subst 315 9 142 233 317
= 311 77
refl 309
law 320
subst 319 7 9 48 321
subst 312 313 289 318 322
addS 6 1
law 324
subst 308 309 289 323 325
intro 326
gen 327
mp 292 305 328
gen 329
mp 12 287 330
intro 331
+ 0 77
= 333 77
imp 3 334
all 335
+ 0 0
= 337 0
ind 3
add0 0
law 340
mp 338 339 341
+ 0 6
= 343 1
s 2
s 264
= 346 77
refl 345
law 348
subst 347 2 1 48 349
addS 0 1
law 351
subst 344 345 77 350 352
intro 353
gen 354
mp 336 342 355
mp 4 332 356"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_binary_auto_a6e435f85607f205
