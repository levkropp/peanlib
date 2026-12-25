import IntMoreReplays

namespace Replay_zbinary_auto_036744bf6374d9d7
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
+ 0 0
z
s 2
+ 1 3
v n1
+ 5 5
+ 6 2
+ 4 7
+ 7 4
= 8 9
all 10
all 11"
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
+ 17 17
+ 34 0
+ 33 35
= 36 1
+ 1 31
+ 1 38
+ 32 39
+ 31 0
+ 1 1
+ 42 32
+ 41 43
+ 35 33
= 1 45
= 45 1
+ 32 42
+ 31 48
+ 32 31
+ 34 50
= 51 1
+ 1 13
+ 32 53
+ 5 54
+ 5 17
+ 5 56
+ 32 57
+ 17 58
= 59 1
+ 5 53
+ 32 61
+ 17 57
+ 32 63
+ 32 1
= 64 65
= 63 1
+ 5 13
+ 1 68
+ 17 56
+ 5 70
= 71 8
v n3
+ 73 8
+ 73 1
+ 5 75
= 74 76
all 77
hyp
spec 29 5 79
spec 78 1 80
spec 27 5 81
refl 69
law 83
subst 72 68 38 82 84
spec 27 13 81
subst 67 69 39 85 86
refl 62
law 88
subst 66 61 39 87 89
+ 17 65
+ 32 25
= 91 92
spec 78 32 80
spec 93 53 94
subst 60 62 40 90 95
+ 5 48
+ 5 97
+ 17 50
+ 17 99
= 100 25
= 99 1
+ 5 42
+ 32 103
+ 17 31
+ 32 105
= 106 65
= 105 1
+ 1 8
+ 5 18
= 110 8
+ 1 17
= 25 112
spec 15 5 79
spec 113 1 114
refl 109
law 116
subst 111 8 13 115 117
spec 27 1 81
subst 108 109 53 118 119
refl 104
law 121
subst 107 103 53 120 122
spec 93 42 94
subst 102 104 54 123 124
refl 98
law 126
subst 101 97 54 125 127
+ 34 1
+ 17 25
= 129 130
+ 73 5
+ 132 1
= 133 74
all 134
spec 23 5 79
spec 135 5 136
spec 131 48 137
subst 52 98 55 128 138
subst 52 55 40 96 139
+ 31 43
+ 34 33
= 142 129
= 33 1
+ 1 65
+ 5 65
+ 32 8
= 146 147
spec 29 1 79
spec 28 32 149
spec 148 1 150
+ 1 32
+ 1 152
+ 5 32
+ 5 154
= 155 8
spec 15 1 79
spec 14 32 157
refl 153
law 159
subst 156 152 65 158 160
+ 31 1
+ 5 8
= 162 163
spec 23 1 79
spec 22 1 165
spec 164 32 166
subst 144 153 145 161 167
subst 144 145 48 151 168
refl 141
law 170
subst 143 43 48 169 171
+ 1 33
= 45 173
add0 31
law 175
refl 44
law 177
subst 174 41 31 176 178
subst 47 141 49 172 179
subst 47 49 40 140 180
subst 46 44 40 181 178
+ 48 31
+ 50 34
= 184 1
+ 42 31
+ 32 186
+ 31 34
+ 32 188
= 189 65
spec 164 31 166
refl 187
law 192
subst 190 186 39 191 193
+ 50 1
+ 32 162
= 195 196
+ 32 5
+ 198 1
= 199 147
all 200
spec 23 32 79
spec 201 42 202
spec 197 31 203
subst 185 187 40 194 204
+ 48 41
+ 50 35
= 207 195
refl 206
law 209
subst 208 41 31 176 210
+ 1 35
= 36 212
+ 43 41
refl 214
law 215
subst 213 43 48 169 216
subst 37 206 183 211 217
subst 37 183 40 205 218
subst 37 40 44 182 219
gen 220
gen 221
intro 222
+ 73 18
= 224 1
+ 73 17
+ 226 5
= 227 1
+ 56 1
+ 17 73
+ 230 1
+ 17 75
= 231 232
spec 135 17 136
spec 233 1 234
= 227 13
+ 1 73
= 75 237
spec 15 17 79
spec 238 5 239
refl 19
law 241
subst 236 18 56 240 242
subst 228 229 26 235 243
= 1 227
+ 226 1
+ 73 25
= 246 247
v n4
+ 249 5
+ 250 1
+ 249 8
= 251 252
all 253
spec 23 17 79
spec 254 5 255
spec 248 1 256
subst 245 19 20 257 242
subst 225 19 26 244 258
gen 259
gen 260
gen 261
mp 30 223 262
intro 263
s 1
+ 18 265
+ 5 265
+ 17 267
= 266 268
imp 21 269
all 270
+ 8 0
+ 1 0
+ 5 273
= 272 274
ind 21
+ 18 0
= 277 1
= 18 25
+ 5 0
= 1 280
add0 1
law 282
refl 273
law 284
subst 281 273 1 283 285
refl 8
law 287
subst 279 1 273 286 288
add0 8
law 290
subst 278 8 274 289 291
mp 275 276 292
+ 226 6
= 294 1
s 19
s 227
= 297 1
s 20
s 224
= 300 1
+ 17 9
s 18
+ 73 303
= 304 75
+ 17 6
= 1 306
addS 5 1
law 308
refl 267
law 310
subst 307 267 9 309 311
refl 302
law 313
subst 305 9 267 312 314
= 1 304
addS 17 8
law 317
subst 316 302 299 318 314
subst 301 302 268 315 319
= 297 265
refl 296
law 322
subst 321 19 20 79 323
subst 298 299 268 320 324
addS 18 1
law 326
subst 295 296 268 325 327
intro 328
gen 329
mp 271 293 330
gen 331
gen 332
mp 24 264 333
intro 334
+ 265 5
= 267 336
imp 14 337
all 338
= 273 2
ind 14
= 280 1
+ 0 5
= 1 343
spec 3 1 79
refl 2
law 346
subst 344 2 1 345 347
subst 342 1 2 348 283
mp 340 341 349
= 306 1
= 303 1
s 13
+ 6 17
= 1 354
spec 11 1 79
spec 10 5 356
refl 336
law 358
subst 355 336 353 357 359
= 303 265
refl 9
law 362
subst 361 8 13 79 363
subst 352 353 336 360 364
subst 351 9 336 365 309
intro 366
gen 367
mp 339 350 368
gen 369
mp 16 335 370
intro 371
+ 6 265
s 267
= 373 374
imp 10 375
all 376
+ 265 0
s 273
= 378 379
ind 10
+ 6 0
= 382 1
= 6 265
refl 265
law 385
subst 384 1 273 286 386
add0 265
law 388
subst 383 265 379 387 389
mp 380 381 390
s 17
+ 392 6
= 393 1
s 7
+ 392 5
s 396
= 397 1
s 9
s 303
= 400 265
refl 399
law 402
subst 401 9 267 312 403
= 397 265
refl 395
law 406
subst 405 7 9 79 407
subst 398 399 374 404 408
addS 6 1
law 410
subst 394 395 374 409 411
intro 412
gen 413
mp 377 391 414
gen 415
mp 12 372 416
intro 417
+ 0 265
= 419 265
imp 3 420
all 421
+ 0 0
= 423 0
ind 3
add0 0
law 426
mp 424 425 427
+ 0 6
= 429 1
s 2
s 343
= 432 265
refl 431
law 434
subst 433 2 1 79 435
addS 0 1
law 437
subst 430 431 265 436 438
intro 439
gen 440
mp 422 428 441
mp 4 418 442"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + n1) + (Nat.succ 0)) + ((n0 + n0) + 0)) = (((n0 + n0) + 0) + ((n1 + n1) + (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + n1) + (Nat.succ 0)) + ((n0 + n0) + 0)) = (((n0 + n0) + 0) + ((n1 + n1) + (Nat.succ 0)))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_036744bf6374d9d7


namespace Replay_zbinary_auto_0f8b5870a2722bbd
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
+ 0 1
+ 1 0
= 2 3
all 4"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
+ 5 0
= 6 1
+ 0 5
= 1 8
hyp
spec 3 1 10
refl 2
law 12
subst 9 2 1 11 13
add0 1
law 15
subst 7 1 2 14 16
gen 17
intro 18
s 1
+ 0 20
= 21 20
imp 3 22
all 23
+ 0 0
= 25 0
ind 3
add0 0
law 28
mp 26 27 29
s 5
+ 0 31
= 32 1
s 2
s 8
= 35 20
refl 34
law 37
subst 36 2 1 10 38
addS 0 1
law 40
subst 33 34 20 39 41
intro 42
gen 43
mp 24 30 44
mp 4 19 45"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((n0 + 0) = (0 + n0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((n0 + 0) = (0 + n0))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_0f8b5870a2722bbd


namespace Replay_zbinary_auto_316f0fb2ad6c77e6
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
v n0
+ 0 1
+ 1 0
= 2 3
all 4"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
+ 0 5
= 6 1
+ 1 0
+ 5 0
= 1 9
add0 1
law 11
refl 8
law 13
subst 10 8 1 12 14
hyp
spec 3 1 16
subst 7 1 8 15 17
gen 18
intro 19
s 1
+ 0 21
= 22 21
imp 3 23
all 24
+ 0 0
= 26 0
ind 3
add0 0
law 29
mp 27 28 30
s 5
+ 0 32
= 33 1
s 2
s 6
= 36 21
refl 35
law 38
subst 37 2 1 16 39
addS 0 1
law 41
subst 34 35 21 40 42
intro 43
gen 44
mp 25 31 45
mp 4 20 46"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((0 + n0) = (n0 + 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((0 + n0) = (n0 + 0))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_316f0fb2ad6c77e6


namespace Replay_zbinary_auto_421faf6b15994a3e
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
s 0
z
+ 2 2
+ 1 3
s 2
+ 0 5
+ 2 6
= 4 7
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
+ 0 0
+ 6 17
= 18 1
s 0
+ 20 1
+ 1 20
+ 0 22
+ 5 20
+ 0 24
= 1 25
= 25 1
+ 0 21
hyp
spec 3 21 29
= 25 2
spec 15 1 29
spec 14 20 32
refl 23
law 34
subst 31 22 21 33 35
subst 27 28 21 30 36
subst 26 23 21 37 35
+ 21 0
add0 21
law 40
+ 21 17
+ 20 5
+ 43 17
+ 43 1
= 44 45
add0 0
law 47
refl 42
law 49
subst 46 17 0 48 50
+ 1 17
= 18 52
s 1
= 6 1
= 1 24
= 24 1
+ 1 0
s 58
+ 5 0
s 60
= 61 54
add0 1
law 63
refl 59
law 65
subst 62 58 1 64 66
addS 1 0
law 68
subst 57 59 54 67 69
refl 22
law 71
subst 56 22 54 70 72
subst 55 22 21 33 73
+ 54 17
refl 75
law 76
subst 53 54 21 74 77
subst 19 42 39 51 78
subst 19 39 21 41 79
subst 19 21 23 38 80
gen 81
intro 82
+ 5 54
+ 54 5
= 84 85
imp 14 86
all 87
= 58 2
ind 14
= 60 1
+ 0 5
= 1 92
spec 3 1 29
refl 2
law 95
subst 93 2 1 94 96
subst 91 1 2 97 64
mp 89 90 98
v n2
+ 100 6
= 101 1
+ 100 5
s 103
= 104 1
s 13
+ 6 100
= 1 107
spec 11 1 29
spec 10 5 109
refl 85
law 111
subst 108 85 106 110 112
= 104 54
refl 9
law 115
subst 114 8 13 29 116
subst 105 106 85 113 117
addS 5 1
law 119
subst 102 9 85 118 120
intro 121
gen 122
mp 88 99 123
gen 124
mp 16 83 125
intro 126
+ 6 54
s 84
= 128 129
imp 10 130
all 131
+ 54 0
= 133 59
ind 10
+ 6 0
= 136 1
= 6 54
= 1 60
refl 58
law 140
subst 139 58 1 64 141
refl 54
law 143
subst 138 1 58 142 144
add0 54
law 146
subst 137 54 59 145 147
mp 134 135 148
s 100
+ 150 6
= 151 1
s 7
+ 150 5
s 154
= 155 1
s 9
s 104
= 158 54
= 1 101
refl 84
law 161
subst 160 84 9 120 162
refl 157
law 164
subst 159 9 84 163 165
= 155 54
refl 153
law 168
subst 167 7 9 29 169
subst 156 157 129 166 170
addS 6 1
law 172
subst 152 153 129 171 173
intro 174
gen 175
mp 132 149 176
gen 177
mp 12 127 178
intro 179
+ 0 54
= 181 54
imp 3 182
all 183
= 17 0
ind 3
mp 185 186 48
+ 0 6
= 188 1
s 2
s 92
= 191 54
refl 190
law 193
subst 192 2 1 29 194
addS 0 1
law 196
subst 189 190 54 195 197
intro 198
gen 199
mp 184 187 200
mp 4 180 201"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((Nat.succ n0) + (0 + 0)) = (0 + (n0 + (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (((Nat.succ n0) + (0 + 0)) = (0 + (n0 + (Nat.succ 0))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_421faf6b15994a3e


namespace Replay_zbinary_auto_8268a28458e7f532
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
+ 0 1
+ 1 0
= 2 3
all 4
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
v n2
+ 17 1
+ 1 17
= 18 19
hyp
spec 15 5 21
spec 20 1 22
gen 23
gen 24
intro 25
s 1
+ 5 27
+ 27 5
= 28 29
imp 14 30
all 31
+ 1 0
= 33 2
ind 14
+ 5 0
= 36 1
+ 0 5
= 1 38
spec 3 1 21
refl 2
law 41
subst 39 2 1 40 42
add0 1
law 44
subst 37 1 2 43 45
mp 34 35 46
+ 17 6
= 48 1
+ 17 5
s 50
= 51 1
s 13
+ 6 17
= 1 54
spec 11 1 21
spec 10 5 56
refl 29
law 58
subst 55 29 53 57 59
= 51 27
refl 9
law 62
subst 61 8 13 21 63
subst 52 53 29 60 64
addS 5 1
law 66
subst 49 9 29 65 67
intro 68
gen 69
mp 32 47 70
gen 71
mp 16 26 72
intro 73
+ 6 27
s 28
= 75 76
imp 10 77
all 78
+ 27 0
s 33
= 80 81
ind 10
+ 6 0
= 84 1
= 6 27
= 1 36
refl 33
law 88
subst 87 33 1 45 89
refl 27
law 91
subst 86 1 33 90 92
add0 27
law 94
subst 85 27 81 93 95
mp 82 83 96
s 17
+ 98 6
= 99 1
s 7
+ 98 5
s 102
= 103 1
s 9
s 51
= 106 27
= 1 48
refl 28
law 109
subst 108 28 9 67 110
refl 105
law 112
subst 107 9 28 111 113
= 103 27
refl 101
law 116
subst 115 7 9 21 117
subst 104 105 76 114 118
addS 6 1
law 120
subst 100 101 76 119 121
intro 122
gen 123
mp 79 97 124
gen 125
mp 12 74 126
intro 127
+ 0 27
= 129 27
imp 3 130
all 131
+ 0 0
= 133 0
ind 3
add0 0
law 136
mp 134 135 137
+ 0 6
= 139 1
s 2
s 38
= 142 27
refl 141
law 144
subst 143 2 1 21 145
addS 0 1
law 147
subst 140 141 27 146 148
intro 149
gen 150
mp 132 138 151
mp 4 128 152"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_8268a28458e7f532


namespace Replay_zbinary_auto_8cc055f820315be7
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
+ 0 1
v n0
+ 1 3
= 2 4
= 0 3
imp 5 6
imp 6 5
bot
imp 8 9
imp 7 10
imp 11 9
all 12
all 13"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
= 5 1
+ 5 0
= 7 2
imp 6 8
imp 8 6
hyp
v n2
= 12 1
+ 12 0
= 14 1
spec 3 1 11
subst 15 2 1 16 11
= 1 14
add0 5
law 19
refl 7
law 21
subst 18 7 5 20 22
subst 13 7 1 17 23
intro 24
mp 10 11 25
+ 0 5
= 1 27
refl 2
law 29
subst 28 2 1 16 30
subst 13 1 2 31 11
subst 15 5 2 32 20
intro 33
mp 9 26 34
intro 35
gen 36
gen 37
intro 38
s 1
+ 0 40
= 41 40
imp 3 42
all 43
+ 0 0
= 45 0
ind 3
add0 0
law 48
mp 46 47 49
s 5
+ 0 51
= 52 1
s 2
s 27
= 55 40
refl 54
law 57
subst 56 2 1 11 58
addS 0 1
law 60
subst 53 54 40 59 61
intro 62
gen 63
mp 44 50 64
mp 4 39 65"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 + 0) = (0 + n1)) → (n0 = n1)) → (((n0 = n1) → ((n0 + 0) = (0 + n1))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 + 0) = (0 + n1)) → (n0 = n1)) ∧ ((n0 = n1) → ((n0 + 0) = (0 + n1)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_8cc055f820315be7


namespace Replay_zbinary_auto_955b4a25eb072634
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
+ 0 1
s 1
+ 2 3
v n0
+ 4 5
+ 5 3
+ 7 1
+ 8 0
= 6 9
all 10
all 11"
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
+ 17 0
s 0
+ 25 26
+ 27 5
= 28 1
+ 26 13
+ 1 26
+ 31 0
+ 32 5
+ 5 26
+ 34 0
+ 35 17
= 1 36
= 36 1
+ 26 1
+ 39 5
+ 26 5
+ 41 1
+ 26 8
= 42 43
all 44
hyp
spec 23 26 46
spec 45 1 47
spec 44 5 48
+ 1 17
= 36 50
= 35 1
+ 39 0
add0 39
law 54
+ 1 0
= 35 56
spec 15 1 46
spec 14 26 58
refl 32
law 60
subst 57 31 39 59 61
subst 52 53 39 55 62
refl 33
law 64
subst 51 32 39 63 65
subst 38 40 30 49 66
subst 37 33 30 67 65
+ 26 17
+ 69 5
= 70 1
+ 26 18
= 72 39
+ 17 1
= 74 50
spec 15 5 46
spec 75 1 76
refl 43
law 78
subst 73 8 13 77 79
+ 69 1
+ 26 74
= 81 82
spec 45 5 47
spec 83 1 84
subst 71 43 30 80 85
= 28 13
+ 5 0
+ 88 26
= 27 1
spec 75 26 76
= 27 31
add0 5
law 93
refl 89
law 95
subst 92 88 5 94 96
subst 90 34 41 91 97
+ 89 1
refl 99
law 100
subst 87 89 41 98 101
subst 29 42 30 86 102
subst 29 30 33 68 103
gen 104
gen 105
intro 106
s 1
+ 18 108
+ 5 108
+ 17 110
= 109 111
imp 21 112
all 113
+ 8 0
+ 5 56
= 115 116
ind 21
+ 18 0
= 119 1
= 18 74
= 1 88
add0 1
law 123
refl 56
law 125
subst 122 56 1 124 126
refl 8
law 128
subst 121 1 56 127 129
add0 8
law 131
subst 120 8 116 130 132
mp 117 118 133
v n3
+ 135 17
+ 136 6
= 137 1
s 19
+ 136 5
s 140
= 141 1
s 20
+ 135 18
s 144
= 145 1
+ 17 9
s 18
+ 135 148
+ 135 1
= 149 150
+ 17 6
= 1 152
addS 5 1
law 154
refl 110
law 156
subst 153 110 9 155 157
refl 147
law 159
subst 151 9 110 158 160
= 1 149
addS 17 8
law 163
subst 162 147 143 164 160
subst 146 147 111 161 165
= 141 108
refl 139
law 168
subst 167 19 20 46 169
subst 142 143 111 166 170
addS 18 1
law 172
subst 138 139 111 171 173
intro 174
gen 175
mp 114 134 176
gen 177
gen 178
mp 24 107 179
intro 180
+ 108 5
= 110 182
imp 14 183
all 184
= 56 2
ind 14
= 88 1
+ 0 5
= 1 189
spec 3 1 46
refl 2
law 192
subst 190 2 1 191 193
subst 188 1 2 194 124
mp 186 187 195
= 152 1
= 148 1
s 13
+ 6 17
= 1 200
spec 11 1 46
spec 10 5 202
refl 182
law 204
subst 201 182 199 203 205
= 148 108
refl 9
law 208
subst 207 8 13 46 209
subst 198 199 182 206 210
subst 197 9 182 211 155
intro 212
gen 213
mp 185 196 214
gen 215
mp 16 181 216
intro 217
+ 6 108
s 110
= 219 220
imp 10 221
all 222
+ 108 0
s 56
= 224 225
ind 10
+ 6 0
= 228 1
= 6 108
refl 108
law 231
subst 230 1 56 127 232
add0 108
law 234
subst 229 108 225 233 235
mp 226 227 236
s 17
+ 238 6
= 239 1
s 7
+ 238 5
s 242
= 243 1
s 9
s 148
= 246 108
refl 245
law 248
subst 247 9 110 158 249
= 243 108
refl 241
law 252
subst 251 7 9 46 253
subst 244 245 220 250 254
addS 6 1
law 256
subst 240 241 220 255 257
intro 258
gen 259
mp 223 237 260
gen 261
mp 12 218 262
intro 263
+ 0 108
= 265 108
imp 3 266
all 267
+ 0 0
= 269 0
ind 3
add0 0
law 272
mp 270 271 273
+ 0 6
= 275 1
s 2
s 189
= 278 108
refl 277
law 280
subst 279 2 1 46 281
addS 0 1
law 283
subst 276 277 108 282 284
intro 285
gen 286
mp 268 274 287
mp 4 264 288"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 + 0) + (Nat.succ 0)) + n1) = (((n1 + (Nat.succ 0)) + 0) + n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 + 0) + (Nat.succ 0)) + n1) = (((n1 + (Nat.succ 0)) + 0) + n0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_955b4a25eb072634


namespace Replay_zbinary_auto_abbe32ecd8c5808f
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
v n0
s 0
+ 1 2
+ 0 3
s 1
+ 0 0
+ 5 6
= 4 7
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
s 0
+ 5 17
+ 0 18
= 19 1
+ 17 1
s 1
+ 0 0
+ 22 23
+ 6 23
= 1 25
= 25 1
+ 21 0
add0 21
law 29
+ 21 23
+ 17 5
+ 32 23
+ 32 1
= 33 34
add0 0
law 36
refl 31
law 38
subst 35 23 0 37 39
+ 1 23
= 25 41
= 6 1
+ 1 17
hyp
spec 15 1 45
spec 14 17 46
= 1 18
= 18 1
+ 1 0
s 50
+ 5 0
s 52
= 53 22
add0 1
law 55
refl 51
law 57
subst 54 50 1 56 58
addS 1 0
law 60
subst 49 51 22 59 61
refl 44
law 63
subst 48 44 22 62 64
subst 43 44 21 47 65
refl 24
law 67
subst 42 22 21 66 68
subst 27 31 28 40 69
subst 27 28 21 30 70
subst 26 24 21 71 68
+ 0 21
spec 3 21 45
= 19 2
+ 0 44
refl 76
law 77
subst 75 44 21 47 78
subst 20 73 21 74 79
subst 20 21 24 72 80
gen 81
intro 82
+ 5 22
+ 22 5
= 84 85
imp 14 86
all 87
= 50 2
ind 14
= 52 1
+ 0 5
= 1 92
spec 3 1 45
refl 2
law 95
subst 93 2 1 94 96
subst 91 1 2 97 56
mp 89 90 98
v n2
+ 100 6
= 101 1
+ 100 5
s 103
= 104 1
s 13
+ 6 100
= 1 107
spec 11 1 45
spec 10 5 109
refl 85
law 111
subst 108 85 106 110 112
= 104 22
refl 9
law 115
subst 114 8 13 45 116
subst 105 106 85 113 117
addS 5 1
law 119
subst 102 9 85 118 120
intro 121
gen 122
mp 88 99 123
gen 124
mp 16 83 125
intro 126
+ 6 22
s 84
= 128 129
imp 10 130
all 131
+ 22 0
= 133 51
ind 10
+ 6 0
= 136 1
= 6 22
= 1 52
refl 50
law 140
subst 139 50 1 56 141
refl 22
law 143
subst 138 1 50 142 144
add0 22
law 146
subst 137 22 51 145 147
mp 134 135 148
s 100
+ 150 6
= 151 1
s 7
+ 150 5
s 154
= 155 1
s 9
s 104
= 158 22
= 1 101
refl 84
law 161
subst 160 84 9 120 162
refl 157
law 164
subst 159 9 84 163 165
= 155 22
refl 153
law 168
subst 167 7 9 45 169
subst 156 157 129 166 170
addS 6 1
law 172
subst 152 153 129 171 173
intro 174
gen 175
mp 132 149 176
gen 177
mp 12 127 178
intro 179
+ 0 22
= 181 22
imp 3 182
all 183
= 23 0
ind 3
mp 185 186 37
+ 0 6
= 188 1
s 2
s 92
= 191 22
refl 190
law 193
subst 192 2 1 45 194
addS 0 1
law 196
subst 189 190 22 195 197
intro 198
gen 199
mp 184 187 200
mp 4 180 201"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((0 + (n0 + (Nat.succ 0))) = ((Nat.succ n0) + (0 + 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, ((0 + (n0 + (Nat.succ 0))) = ((Nat.succ n0) + (0 + 0)))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_abbe32ecd8c5808f


namespace Replay_zbinary_auto_ca3139fbcf285318
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
+ 0 0
z
+ 1 2
v n1
+ 4 4
s 2
+ 5 6
+ 3 7
+ 7 3
= 8 9
all 10
all 11"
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
+ 31 0
+ 17 17
s 0
+ 33 34
+ 32 35
= 36 1
+ 1 31
+ 1 38
+ 34 39
+ 31 34
+ 1 1
+ 42 0
+ 41 43
+ 35 32
= 1 45
= 45 1
+ 34 31
+ 48 42
+ 34 33
+ 50 31
= 51 1
+ 31 42
+ 34 53
+ 33 31
+ 34 55
+ 34 1
= 56 57
= 55 1
+ 1 13
+ 5 60
+ 5 17
+ 5 62
+ 17 63
= 64 1
+ 5 13
+ 1 66
+ 17 62
+ 5 68
= 69 8
v n3
+ 71 8
+ 71 1
+ 5 73
= 72 74
all 75
hyp
spec 29 5 77
spec 76 1 78
spec 27 5 79
refl 67
law 81
subst 70 66 38 80 82
spec 27 13 79
subst 65 67 39 83 84
+ 5 42
+ 5 86
+ 17 31
+ 17 88
= 89 25
= 88 1
+ 1 8
+ 5 18
= 93 8
+ 1 17
= 25 95
spec 15 5 77
spec 96 1 97
refl 92
law 99
subst 94 8 13 98 100
spec 27 1 79
subst 91 92 60 101 102
refl 87
law 104
subst 90 86 60 103 105
+ 33 1
+ 17 25
= 107 108
+ 71 5
+ 110 1
= 111 72
all 112
spec 23 5 77
spec 113 5 114
spec 109 42 115
subst 59 87 61 106 116
subst 59 61 39 85 117
refl 54
law 119
subst 58 53 39 118 120
+ 50 1
+ 34 107
= 122 123
+ 34 5
+ 125 1
+ 34 8
= 126 127
all 128
spec 23 34 77
spec 129 31 130
spec 124 42 131
subst 52 54 40 121 132
+ 48 43
+ 50 32
= 135 122
add0 42
law 137
refl 134
law 139
subst 136 43 42 138 140
+ 1 32
= 45 142
= 35 1
+ 5 125
+ 17 57
+ 34 25
= 146 147
spec 76 34 78
spec 148 5 149
+ 5 34
+ 5 151
+ 17 34
+ 17 153
= 154 25
spec 96 34 97
refl 152
law 157
subst 155 151 125 156 158
spec 109 34 115
subst 144 152 145 159 160
subst 144 145 48 150 161
refl 44
law 163
subst 143 41 48 162 164
subst 47 134 49 141 165
subst 47 49 40 133 166
subst 46 44 40 167 164
+ 42 48
+ 31 50
= 170 1
+ 34 38
+ 1 172
+ 5 57
= 174 127
spec 29 1 77
spec 28 34 176
spec 175 38 177
+ 1 48
+ 1 179
+ 5 50
+ 5 181
= 182 8
spec 175 31 177
refl 180
law 185
subst 183 179 172 184 186
+ 31 1
+ 5 8
= 188 189
spec 23 1 77
spec 22 1 191
spec 190 48 192
subst 171 180 173 187 193
subst 171 173 40 178 194
+ 42 41
+ 31 35
= 197 188
refl 196
law 199
subst 198 41 48 162 200
+ 1 35
= 36 202
+ 43 41
refl 204
law 205
subst 203 43 42 138 206
subst 37 196 169 201 207
subst 37 169 40 195 208
subst 37 40 44 168 209
gen 210
gen 211
intro 212
+ 71 18
= 214 1
+ 71 17
+ 216 5
= 217 1
+ 62 1
+ 17 71
+ 220 1
+ 17 73
= 221 222
spec 113 17 114
spec 223 1 224
= 217 13
+ 1 71
= 73 227
spec 15 17 77
spec 228 5 229
refl 19
law 231
subst 226 18 62 230 232
subst 218 219 26 225 233
= 1 217
+ 216 1
+ 71 25
= 236 237
v n4
+ 239 5
+ 240 1
+ 239 8
= 241 242
all 243
spec 23 17 77
spec 244 5 245
spec 238 1 246
subst 235 19 20 247 232
subst 215 19 26 234 248
gen 249
gen 250
gen 251
mp 30 213 252
intro 253
s 1
+ 18 255
+ 5 255
+ 17 257
= 256 258
imp 21 259
all 260
+ 8 0
+ 1 0
+ 5 263
= 262 264
ind 21
+ 18 0
= 267 1
= 18 25
+ 5 0
= 1 270
add0 1
law 272
refl 263
law 274
subst 271 263 1 273 275
refl 8
law 277
subst 269 1 263 276 278
add0 8
law 280
subst 268 8 264 279 281
mp 265 266 282
+ 216 6
= 284 1
s 19
s 217
= 287 1
s 20
s 214
= 290 1
+ 17 9
s 18
+ 71 293
= 294 73
+ 17 6
= 1 296
addS 5 1
law 298
refl 257
law 300
subst 297 257 9 299 301
refl 292
law 303
subst 295 9 257 302 304
= 1 294
addS 17 8
law 307
subst 306 292 289 308 304
subst 291 292 258 305 309
= 287 255
refl 286
law 312
subst 311 19 20 77 313
subst 288 289 258 310 314
addS 18 1
law 316
subst 285 286 258 315 317
intro 318
gen 319
mp 261 283 320
gen 321
gen 322
mp 24 254 323
intro 324
+ 255 5
= 257 326
imp 14 327
all 328
= 263 2
ind 14
= 270 1
+ 0 5
= 1 333
spec 3 1 77
refl 2
law 336
subst 334 2 1 335 337
subst 332 1 2 338 273
mp 330 331 339
= 296 1
= 293 1
s 13
+ 6 17
= 1 344
spec 11 1 77
spec 10 5 346
refl 326
law 348
subst 345 326 343 347 349
= 293 255
refl 9
law 352
subst 351 8 13 77 353
subst 342 343 326 350 354
subst 341 9 326 355 299
intro 356
gen 357
mp 329 340 358
gen 359
mp 16 325 360
intro 361
+ 6 255
s 257
= 363 364
imp 10 365
all 366
+ 255 0
s 263
= 368 369
ind 10
+ 6 0
= 372 1
= 6 255
refl 255
law 375
subst 374 1 263 276 376
add0 255
law 378
subst 373 255 369 377 379
mp 370 371 380
s 17
+ 382 6
= 383 1
s 7
+ 382 5
s 386
= 387 1
s 9
s 293
= 390 255
refl 389
law 392
subst 391 9 257 302 393
= 387 255
refl 385
law 396
subst 395 7 9 77 397
subst 388 389 364 394 398
addS 6 1
law 400
subst 384 385 364 399 401
intro 402
gen 403
mp 367 381 404
gen 405
mp 12 362 406
intro 407
+ 0 255
= 409 255
imp 3 410
all 411
+ 0 0
= 413 0
ind 3
add0 0
law 416
mp 414 415 417
+ 0 6
= 419 1
s 2
s 333
= 422 255
refl 421
law 424
subst 423 2 1 77 425
addS 0 1
law 427
subst 420 421 255 426 428
intro 429
gen 430
mp 412 418 431
mp 4 408 432"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + n1) + 0) + ((n0 + n0) + (Nat.succ 0))) = (((n0 + n0) + (Nat.succ 0)) + ((n1 + n1) + 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n1 + n1) + 0) + ((n0 + n0) + (Nat.succ 0))) = (((n0 + n0) + (Nat.succ 0)) + ((n1 + n1) + 0))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_ca3139fbcf285318


namespace Replay_zbinary_auto_cea571b23599912b
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
s 1
+ 0 2
v n1
+ 4 1
+ 3 5
+ 5 3
= 6 7
all 8
all 9"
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
s 0
+ 5 31
+ 17 0
+ 32 33
= 34 1
+ 31 13
+ 5 0
+ 1 31
+ 37 38
+ 33 32
= 1 40
= 40 1
+ 31 1
+ 5 43
+ 31 5
+ 17 45
= 46 1
+ 31 8
+ 31 18
= 49 43
+ 1 17
= 25 51
hyp
spec 15 5 53
spec 52 1 54
refl 48
law 56
subst 50 8 13 55 57
+ 17 43
+ 31 25
= 59 60
v n3
+ 62 8
+ 62 1
+ 5 64
= 63 65
all 66
spec 29 5 53
spec 67 31 68
spec 61 1 69
subst 47 48 36 58 70
+ 5 38
+ 17 32
= 73 25
spec 15 1 53
spec 14 31 75
refl 72
law 77
subst 74 38 43 76 78
+ 1 32
= 40 80
add0 5
law 82
refl 39
law 84
subst 81 37 5 83 85
subst 42 72 44 79 86
subst 42 44 36 71 87
subst 41 39 36 88 85
+ 43 5
+ 45 1
= 91 48
all 92
spec 23 31 53
spec 93 1 94
spec 92 5 95
+ 43 37
+ 45 33
= 98 91
refl 97
law 100
subst 99 37 5 83 101
+ 1 33
= 34 103
+ 38 37
refl 105
law 106
subst 104 38 43 76 107
subst 35 97 90 102 108
subst 35 90 36 96 109
subst 35 36 39 89 110
gen 111
gen 112
intro 113
+ 62 18
= 115 1
+ 62 17
+ 117 5
= 118 1
+ 5 17
+ 120 1
+ 17 62
+ 122 1
+ 17 64
= 123 124
+ 62 5
+ 126 1
= 127 63
all 128
spec 23 5 53
spec 129 17 130
spec 125 1 131
= 118 13
+ 1 62
= 64 134
spec 15 17 53
spec 135 5 136
refl 19
law 138
subst 133 18 120 137 139
subst 119 121 26 132 140
= 1 118
+ 117 1
+ 62 25
= 143 144
v n4
+ 146 5
+ 147 1
+ 146 8
= 148 149
all 150
spec 23 17 53
spec 151 5 152
spec 145 1 153
subst 142 19 20 154 139
subst 116 19 26 141 155
gen 156
gen 157
gen 158
mp 30 114 159
intro 160
s 1
+ 18 162
+ 5 162
+ 17 164
= 163 165
imp 21 166
all 167
+ 8 0
+ 1 0
+ 5 170
= 169 171
ind 21
+ 18 0
= 174 1
= 18 25
= 1 37
add0 1
law 178
refl 170
law 180
subst 177 170 1 179 181
refl 8
law 183
subst 176 1 170 182 184
add0 8
law 186
subst 175 8 171 185 187
mp 172 173 188
+ 117 6
= 190 1
s 19
s 118
= 193 1
s 20
s 115
= 196 1
+ 17 9
s 18
+ 62 199
= 200 64
+ 17 6
= 1 202
addS 5 1
law 204
refl 164
law 206
subst 203 164 9 205 207
refl 198
law 209
subst 201 9 164 208 210
= 1 200
addS 17 8
law 213
subst 212 198 195 214 210
subst 197 198 165 211 215
= 193 162
refl 192
law 218
subst 217 19 20 53 219
subst 194 195 165 216 220
addS 18 1
law 222
subst 191 192 165 221 223
intro 224
gen 225
mp 168 189 226
gen 227
gen 228
mp 24 161 229
intro 230
+ 162 5
= 164 232
imp 14 233
all 234
= 170 2
ind 14
= 37 1
+ 0 5
= 1 239
spec 3 1 53
refl 2
law 242
subst 240 2 1 241 243
subst 238 1 2 244 179
mp 236 237 245
= 202 1
= 199 1
s 13
+ 6 17
= 1 250
spec 11 1 53
spec 10 5 252
refl 232
law 254
subst 251 232 249 253 255
= 199 162
refl 9
law 258
subst 257 8 13 53 259
subst 248 249 232 256 260
subst 247 9 232 261 205
intro 262
gen 263
mp 235 246 264
gen 265
mp 16 231 266
intro 267
+ 6 162
s 164
= 269 270
imp 10 271
all 272
+ 162 0
s 170
= 274 275
ind 10
+ 6 0
= 278 1
= 6 162
refl 162
law 281
subst 280 1 170 182 282
add0 162
law 284
subst 279 162 275 283 285
mp 276 277 286
s 17
+ 288 6
= 289 1
s 7
+ 288 5
s 292
= 293 1
s 9
s 199
= 296 162
refl 295
law 298
subst 297 9 164 208 299
= 293 162
refl 291
law 302
subst 301 7 9 53 303
subst 294 295 270 300 304
addS 6 1
law 306
subst 290 291 270 305 307
intro 308
gen 309
mp 273 287 310
gen 311
mp 12 268 312
intro 313
+ 0 162
= 315 162
imp 3 316
all 317
+ 0 0
= 319 0
ind 3
add0 0
law 322
mp 320 321 323
+ 0 6
= 325 1
s 2
s 239
= 328 162
refl 327
law 330
subst 329 2 1 53 331
addS 0 1
law 333
subst 326 327 162 332 334
intro 335
gen 336
mp 318 324 337
mp 4 314 338"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + (Nat.succ 0)) + (n0 + 0)) = ((n0 + 0) + (n1 + (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + (Nat.succ 0)) + (n0 + 0)) = ((n0 + 0) + (n1 + (Nat.succ 0)))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_cea571b23599912b


namespace Replay_zbinary_auto_d57e018bdf190541
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
= 1 1"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
+ 0 0
refl 1
law 2"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    ((0 + 0) = (0 + 0)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    ((0 + 0) = (0 + 0)) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_d57e018bdf190541


namespace Replay_zbinary_auto_fcdc6df0b39efee1
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
+ 0 1
v n1
s 1
+ 3 4
+ 2 5
+ 5 2
= 6 7
all 8
all 9"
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
+ 5 0
s 0
+ 17 32
+ 31 33
= 34 1
+ 32 13
+ 5 32
+ 1 0
+ 37 38
+ 33 31
= 1 40
= 40 1
+ 32 5
+ 43 1
+ 32 17
+ 45 5
= 46 1
+ 32 8
+ 32 18
+ 32 1
= 49 50
+ 1 17
= 25 52
hyp
spec 15 5 54
spec 53 1 55
refl 48
law 57
subst 51 8 13 56 58
+ 45 1
+ 32 25
= 60 61
= 44 48
all 63
spec 23 32 54
spec 64 5 65
spec 62 1 66
subst 47 48 36 59 67
+ 43 38
+ 45 31
= 70 60
add0 1
law 72
refl 69
law 74
subst 71 38 1 73 75
+ 1 31
= 40 77
spec 53 32 55
refl 39
law 80
subst 78 37 43 79 81
subst 42 69 44 76 82
subst 42 44 36 68 83
subst 41 39 36 84 81
+ 1 43
+ 5 50
= 87 48
spec 29 1 54
spec 28 32 89
spec 88 5 90
+ 1 37
+ 5 33
= 93 8
refl 92
law 95
subst 94 37 43 79 96
+ 1 33
= 34 98
+ 38 37
refl 100
law 101
subst 99 38 1 73 102
subst 35 92 86 97 103
subst 35 86 36 91 104
subst 35 36 39 85 105
gen 106
gen 107
intro 108
v n3
+ 110 18
= 111 1
+ 110 17
+ 113 5
= 114 1
+ 5 17
+ 116 1
+ 17 110
+ 118 1
+ 110 1
+ 17 120
= 119 121
+ 110 5
+ 123 1
+ 110 8
= 124 125
all 126
spec 23 5 54
spec 127 17 128
spec 122 1 129
= 114 13
+ 1 110
= 120 132
spec 15 17 54
spec 133 5 134
refl 19
law 136
subst 131 18 116 135 137
subst 115 117 26 130 138
= 1 114
+ 113 1
+ 110 25
= 141 142
v n4
+ 144 5
+ 145 1
+ 144 8
= 146 147
all 148
spec 23 17 54
spec 149 5 150
spec 143 1 151
subst 140 19 20 152 137
subst 112 19 26 139 153
gen 154
gen 155
gen 156
mp 30 109 157
intro 158
s 1
+ 18 160
+ 5 160
+ 17 162
= 161 163
imp 21 164
all 165
+ 8 0
+ 5 38
= 167 168
ind 21
+ 18 0
= 171 1
= 18 25
= 1 31
refl 38
law 175
subst 174 38 1 73 176
refl 8
law 178
subst 173 1 38 177 179
add0 8
law 181
subst 172 8 168 180 182
mp 169 170 183
+ 113 6
= 185 1
s 19
s 114
= 188 1
s 20
s 111
= 191 1
+ 17 9
s 18
+ 110 194
= 195 120
+ 17 6
= 1 197
addS 5 1
law 199
refl 162
law 201
subst 198 162 9 200 202
refl 193
law 204
subst 196 9 162 203 205
= 1 195
addS 17 8
law 208
subst 207 193 190 209 205
subst 192 193 163 206 210
= 188 160
refl 187
law 213
subst 212 19 20 54 214
subst 189 190 163 211 215
addS 18 1
law 217
subst 186 187 163 216 218
intro 219
gen 220
mp 166 184 221
gen 222
gen 223
mp 24 159 224
intro 225
+ 160 5
= 162 227
imp 14 228
all 229
= 38 2
ind 14
= 31 1
+ 0 5
= 1 234
spec 3 1 54
refl 2
law 237
subst 235 2 1 236 238
subst 233 1 2 239 73
mp 231 232 240
= 197 1
= 194 1
s 13
+ 6 17
= 1 245
spec 11 1 54
spec 10 5 247
refl 227
law 249
subst 246 227 244 248 250
= 194 160
refl 9
law 253
subst 252 8 13 54 254
subst 243 244 227 251 255
subst 242 9 227 256 200
intro 257
gen 258
mp 230 241 259
gen 260
mp 16 226 261
intro 262
+ 6 160
s 162
= 264 265
imp 10 266
all 267
+ 160 0
s 38
= 269 270
ind 10
+ 6 0
= 273 1
= 6 160
refl 160
law 276
subst 275 1 38 177 277
add0 160
law 279
subst 274 160 270 278 280
mp 271 272 281
s 17
+ 283 6
= 284 1
s 7
+ 283 5
s 287
= 288 1
s 9
s 194
= 291 160
refl 290
law 293
subst 292 9 162 203 294
= 288 160
refl 286
law 297
subst 296 7 9 54 298
subst 289 290 265 295 299
addS 6 1
law 301
subst 285 286 265 300 302
intro 303
gen 304
mp 268 282 305
gen 306
mp 12 263 307
intro 308
+ 0 160
= 310 160
imp 3 311
all 312
+ 0 0
= 314 0
ind 3
add0 0
law 317
mp 315 316 318
+ 0 6
= 320 1
s 2
s 234
= 323 160
refl 322
law 325
subst 324 2 1 54 326
addS 0 1
law 328
subst 321 322 160 327 329
intro 330
gen 331
mp 313 319 332
mp 4 309 333"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + 0) + (n0 + (Nat.succ 0))) = ((n0 + (Nat.succ 0)) + (n1 + 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 + 0) + (n0 + (Nat.succ 0))) = ((n0 + (Nat.succ 0)) + (n1 + 0))))) :=
  exportedNegative

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_zbinary_auto_fcdc6df0b39efee1
