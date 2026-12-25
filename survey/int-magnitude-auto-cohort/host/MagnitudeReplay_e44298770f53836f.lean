import IntMoreReplays

namespace Replay_magnitude_auto_e44298770f53836f
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
= 1 1
s 0
+ 3 0
+ 0 3
= 4 5
= 5 4
v n0
s 8
s 9
+ 10 0
s 3
+ 12 8
+ 0 13
= 11 14
+ 13 0
= 16 14
= 14 11
bot
imp 17 19
imp 18 20
imp 21 19
imp 22 19
imp 18 23
imp 24 19
imp 25 19
imp 17 26
imp 27 19
imp 28 19
imp 15 29
imp 30 19
imp 31 19
imp 15 32
imp 33 19
imp 34 19
imp 6 35
imp 36 19
imp 37 19
imp 7 38
imp 39 19
imp 40 19
imp 7 41
imp 42 19
imp 43 19
imp 6 44
imp 45 19
imp 46 19
imp 6 47
imp 48 19
imp 49 19
imp 6 50
imp 51 19
imp 52 19
imp 2 53
imp 54 19
imp 55 19
imp 2 56
imp 57 19
imp 58 19
imp 2 59
imp 60 19
all 61"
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
+ 0 0
= 25 25
s 0
+ 27 0
+ 0 27
= 28 29
= 29 28
s 1
s 32
+ 33 0
s 27
+ 35 1
+ 0 36
= 34 37
+ 36 0
= 39 37
= 37 34
bot
imp 40 42
imp 41 43
imp 44 42
imp 45 42
imp 41 46
imp 47 42
imp 48 42
imp 40 49
imp 50 42
imp 51 42
imp 38 52
imp 53 42
imp 54 42
imp 38 55
imp 56 42
imp 57 42
imp 30 58
imp 59 42
imp 60 42
imp 31 61
imp 62 42
imp 63 42
imp 31 64
imp 65 42
imp 66 42
imp 30 67
imp 68 42
imp 69 42
imp 30 70
imp 71 42
imp 72 42
imp 30 73
imp 74 42
imp 75 42
imp 26 76
imp 77 42
imp 78 42
imp 26 79
imp 80 42
hyp
refl 25
law 83
mp 26 82 84
= 28 1
= 1 29
spec 3 27 82
refl 29
law 89
subst 87 29 27 88 90
add0 27
law 92
subst 86 27 29 91 93
mp 30 82 94
= 29 1
= 1 28
refl 28
law 98
subst 97 28 27 93 99
subst 96 27 28 100 88
mp 31 82 101
s 6
+ 103 0
= 104 1
+ 27 1
+ 27 106
+ 35 5
+ 0 108
= 1 109
= 109 1
+ 0 107
spec 3 107 82
= 109 2
= 108 1
+ 27 27
+ 116 1
= 117 107
+ 27 5
+ 119 1
+ 27 8
= 120 121
all 122
spec 23 27 82
spec 123 27 124
spec 118 1 125
= 108 13
= 1 116
= 116 1
s 28
= 130 32
refl 130
law 132
subst 131 28 27 93 133
addS 27 0
law 135
subst 129 130 35 134 136
refl 116
law 138
subst 128 116 35 137 139
refl 36
law 141
subst 127 35 116 140 142
subst 115 117 107 126 143
refl 37
law 145
subst 114 36 107 144 146
subst 111 112 107 113 147
subst 110 37 107 148 146
+ 107 0
add0 107
law 151
+ 1 0
= 104 153
= 103 1
+ 106 27
+ 119 27
= 157 1
+ 1 27
+ 27 159
+ 5 27
+ 27 161
= 162 106
spec 15 1 82
spec 14 27 164
refl 160
law 166
subst 163 159 106 165 167
spec 123 1 124
spec 122 27 169
subst 158 160 107 168 170
s 106
= 1 157
+ 106 0
s 174
+ 119 0
s 176
= 177 32
add0 106
law 179
refl 175
law 181
subst 178 174 106 180 182
addS 106 0
law 184
subst 158 175 172 183 185
refl 156
law 187
subst 173 156 172 186 188
= 103 32
= 6 1
= 1 161
= 161 1
s 153
+ 5 0
s 195
= 196 32
add0 1
law 198
refl 194
law 200
subst 197 153 1 199 201
addS 1 0
law 203
subst 193 194 32 202 204
refl 159
law 206
subst 192 159 32 205 207
subst 191 159 106 165 208
refl 33
law 210
subst 190 32 106 209 211
subst 155 172 156 189 212
subst 155 156 107 171 213
refl 34
law 215
subst 154 33 107 214 216
subst 105 150 107 152 217
subst 105 107 37 149 218
mp 38 82 219
+ 108 0
= 221 1
= 221 153
refl 39
law 224
subst 223 36 107 144 225
subst 222 150 107 152 226
subst 222 107 37 149 227
mp 40 82 228
= 1 104
subst 230 34 107 218 216
subst 111 107 34 231 148
mp 41 82 232
mp 40 233 228
intro 234
mp 45 233 235
intro 236
mp 48 229 237
intro 238
mp 51 220 239
intro 240
mp 54 220 241
intro 242
mp 57 95 243
intro 244
mp 60 102 245
intro 246
mp 63 102 247
intro 248
mp 66 95 249
intro 250
mp 69 95 251
intro 252
mp 72 95 253
intro 254
mp 75 85 255
intro 256
mp 78 85 257
intro 258
mp 81 85 259
intro 260
gen 261
intro 262
+ 18 32
+ 5 32
+ 17 265
= 264 266
imp 21 267
all 268
+ 8 0
+ 5 153
= 270 271
ind 21
+ 18 0
= 274 1
+ 17 1
= 18 276
= 1 195
refl 153
law 279
subst 278 153 1 199 280
refl 8
law 282
subst 277 1 153 281 283
add0 8
law 285
subst 275 8 271 284 286
mp 272 273 287
v n3
+ 289 17
+ 290 6
= 291 1
s 19
+ 290 5
s 294
= 295 1
s 20
+ 289 18
s 298
= 299 1
+ 17 9
s 18
+ 289 302
+ 289 1
= 303 304
+ 17 6
= 1 306
addS 5 1
law 308
refl 265
law 310
subst 307 265 9 309 311
refl 301
law 313
subst 305 9 265 312 314
= 1 303
addS 17 8
law 317
subst 316 301 297 318 314
subst 300 301 266 315 319
= 295 32
refl 293
law 322
subst 321 19 20 82 323
subst 296 297 266 320 324
addS 18 1
law 326
subst 292 293 266 325 327
intro 328
gen 329
mp 269 288 330
gen 331
gen 332
mp 24 263 333
intro 334
+ 32 5
= 265 336
imp 14 337
all 338
= 153 2
ind 14
= 195 1
+ 0 5
= 1 343
spec 3 1 82
refl 2
law 346
subst 344 2 1 345 347
subst 342 1 2 348 199
mp 340 341 349
= 306 1
= 302 1
s 13
+ 6 17
= 1 354
spec 11 1 82
spec 10 5 356
refl 336
law 358
subst 355 336 353 357 359
= 302 32
refl 9
law 362
subst 361 8 13 82 363
subst 352 353 336 360 364
subst 351 9 336 365 309
intro 366
gen 367
mp 339 350 368
gen 369
mp 16 335 370
intro 371
+ 6 32
s 265
= 373 374
imp 10 375
all 376
+ 32 0
= 378 194
ind 10
+ 6 0
= 381 1
= 6 32
refl 32
law 384
subst 383 1 153 281 385
add0 32
law 387
subst 382 32 194 386 388
mp 379 380 389
s 17
+ 391 6
= 392 1
s 7
+ 391 5
s 395
= 396 1
s 9
s 302
= 399 32
refl 398
law 401
subst 400 9 265 312 402
= 396 32
refl 394
law 405
subst 404 7 9 82 406
subst 397 398 374 403 407
addS 6 1
law 409
subst 393 394 374 408 410
intro 411
gen 412
mp 377 390 413
gen 414
mp 12 372 415
intro 416
+ 0 32
= 418 32
imp 3 419
all 420
= 25 0
ind 3
add0 0
law 424
mp 422 423 425
+ 0 6
= 427 1
s 2
s 343
= 430 32
refl 429
law 432
subst 431 2 1 82 433
addS 0 1
law 435
subst 428 429 32 434 436
intro 437
gen 438
mp 421 426 439
mp 4 417 440"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → (((((((Nat.succ (Nat.succ 0)) + n0) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((Nat.succ (Nat.succ 0)) + n0) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ (((((Nat.succ (Nat.succ 0)) + n0) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((((Nat.succ (Nat.succ 0)) + n0) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0)))))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_magnitude_auto_e44298770f53836f
