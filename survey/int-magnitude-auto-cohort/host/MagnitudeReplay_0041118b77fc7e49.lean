import IntMoreReplays

namespace Replay_magnitude_auto_0041118b77fc7e49
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
= 1 1
bot
imp 2 3
imp 4 3
s 0
+ 6 0
+ 0 6
= 7 8
= 7 1
imp 10 3
imp 11 9
= 8 7
= 1 7
imp 14 3
imp 15 9
v n0
s 17
s 18
+ 19 0
+ 6 17
s 21
+ 0 22
= 20 23
= 20 1
imp 25 3
imp 26 9
= 23 20
= 1 20
imp 29 3
imp 30 9
imp 31 3
imp 13 32
imp 33 3
imp 34 3
imp 28 35
imp 36 3
imp 37 3
imp 27 38
imp 39 3
imp 40 3
imp 9 41
imp 42 3
imp 43 3
imp 24 44
imp 45 3
imp 46 3
imp 16 47
imp 48 3
imp 49 3
imp 13 50
imp 51 3
imp 52 3
imp 13 53
imp 54 3
imp 55 3
imp 12 56
imp 57 3
imp 58 3
imp 9 59
imp 60 3
imp 61 3
imp 9 62
imp 63 3
imp 64 3
imp 5 65
imp 66 3
all 67"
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
s 0
+ 25 0
+ 0 25
= 26 27
+ 0 0
= 26 29
bot
imp 30 31
imp 32 28
= 27 26
= 29 26
imp 35 31
imp 36 28
s 1
s 38
+ 39 0
+ 25 1
s 41
+ 0 42
= 40 43
= 40 29
imp 45 31
imp 46 28
= 43 40
= 29 40
imp 49 31
imp 50 28
imp 51 31
imp 34 52
imp 53 31
imp 54 31
imp 48 55
imp 56 31
imp 57 31
imp 47 58
imp 59 31
imp 60 31
imp 28 61
imp 62 31
imp 63 31
imp 44 64
imp 65 31
imp 66 31
imp 37 67
imp 68 31
imp 69 31
imp 34 70
imp 71 31
imp 72 31
imp 34 73
imp 74 31
imp 75 31
imp 33 76
imp 77 31
imp 78 31
imp 28 79
imp 80 31
imp 81 31
imp 28 82
imp 83 31
= 29 29
imp 85 31
imp 86 31
hyp
intro 88
refl 29
law 90
mp 85 88 91
mp 31 89 92
intro 93
mp 87 88 94
= 26 1
= 1 27
spec 3 25 88
refl 27
law 99
subst 97 27 25 98 100
add0 25
law 102
subst 96 25 27 101 103
mp 28 88 104
intro 104
mp 33 88 106
= 27 1
= 1 26
refl 26
law 110
subst 109 26 25 103 111
subst 108 25 26 112 98
mp 34 88 113
mp 37 88 106
s 6
+ 116 0
= 117 1
+ 25 41
+ 25 5
s 120
+ 0 121
= 1 122
= 122 1
+ 0 119
spec 3 119 88
= 122 2
= 121 1
+ 41 25
+ 120 25
= 130 1
+ 1 25
+ 25 132
+ 5 25
+ 25 134
= 135 41
spec 15 1 88
spec 14 25 137
refl 133
law 139
subst 136 132 41 138 140
+ 120 1
+ 25 8
= 142 143
all 144
spec 23 25 88
spec 145 1 146
spec 144 25 147
subst 131 133 119 141 148
= 1 130
+ 41 0
s 151
+ 120 0
s 153
= 154 38
add0 41
law 156
refl 152
law 158
subst 155 151 41 157 159
addS 41 0
law 161
subst 131 152 42 160 162
refl 129
law 164
subst 150 129 42 163 165
subst 128 129 119 149 166
refl 43
law 168
subst 127 42 119 167 169
subst 124 125 119 126 170
subst 123 43 119 171 169
+ 119 0
add0 119
law 174
+ 1 0
= 117 176
= 116 1
= 116 38
= 6 1
= 1 134
= 134 1
s 176
+ 5 0
s 184
= 185 38
add0 1
law 187
refl 183
law 189
subst 186 176 1 188 190
addS 1 0
law 192
subst 182 183 38 191 193
refl 132
law 195
subst 181 132 38 194 196
subst 180 132 41 138 197
refl 39
law 199
subst 179 38 41 198 200
subst 178 42 129 166 201
subst 178 129 119 149 202
refl 40
law 204
subst 177 39 119 203 205
subst 118 173 119 175 206
subst 118 119 43 172 207
mp 44 88 208
mp 47 88 106
= 1 117
subst 211 40 119 207 205
subst 124 119 40 212 171
mp 48 88 213
mp 51 114 106
intro 215
mp 54 214 216
intro 217
mp 57 210 218
intro 219
mp 60 105 220
intro 221
mp 63 209 222
intro 223
mp 66 115 224
intro 225
mp 69 114 226
intro 227
mp 72 114 228
intro 229
mp 75 107 230
intro 231
mp 78 105 232
intro 233
mp 81 105 234
intro 235
mp 84 95 236
intro 237
gen 238
intro 239
+ 18 38
+ 5 38
+ 17 242
= 241 243
imp 21 244
all 245
+ 8 0
+ 5 176
= 247 248
ind 21
+ 18 0
= 251 1
+ 17 1
= 18 253
= 1 184
refl 176
law 256
subst 255 176 1 188 257
refl 8
law 259
subst 254 1 176 258 260
add0 8
law 262
subst 252 8 248 261 263
mp 249 250 264
v n3
+ 266 17
+ 267 6
= 268 1
s 19
+ 267 5
s 271
= 272 1
s 20
+ 266 18
s 275
= 276 1
+ 17 9
s 18
+ 266 279
+ 266 1
= 280 281
+ 17 6
= 1 283
addS 5 1
law 285
refl 242
law 287
subst 284 242 9 286 288
refl 278
law 290
subst 282 9 242 289 291
= 1 280
addS 17 8
law 294
subst 293 278 274 295 291
subst 277 278 243 292 296
= 272 38
refl 270
law 299
subst 298 19 20 88 300
subst 273 274 243 297 301
addS 18 1
law 303
subst 269 270 243 302 304
intro 305
gen 306
mp 246 265 307
gen 308
gen 309
mp 24 240 310
intro 311
+ 38 5
= 242 313
imp 14 314
all 315
= 176 2
ind 14
= 184 1
+ 0 5
= 1 320
spec 3 1 88
refl 2
law 323
subst 321 2 1 322 324
subst 319 1 2 325 188
mp 317 318 326
= 283 1
= 279 1
s 13
+ 6 17
= 1 331
spec 11 1 88
spec 10 5 333
refl 313
law 335
subst 332 313 330 334 336
= 279 38
refl 9
law 339
subst 338 8 13 88 340
subst 329 330 313 337 341
subst 328 9 313 342 286
intro 343
gen 344
mp 316 327 345
gen 346
mp 16 312 347
intro 348
+ 6 38
s 242
= 350 351
imp 10 352
all 353
+ 38 0
= 355 183
ind 10
+ 6 0
= 358 1
= 6 38
refl 38
law 361
subst 360 1 176 258 362
add0 38
law 364
subst 359 38 183 363 365
mp 356 357 366
s 17
+ 368 6
= 369 1
s 7
+ 368 5
s 372
= 373 1
s 9
s 279
= 376 38
refl 375
law 378
subst 377 9 242 289 379
= 373 38
refl 371
law 382
subst 381 7 9 88 383
subst 374 375 351 380 384
addS 6 1
law 386
subst 370 371 351 385 387
intro 388
gen 389
mp 354 367 390
gen 391
mp 12 349 392
intro 393
+ 0 38
= 395 38
imp 3 396
all 397
= 29 0
ind 3
add0 0
law 401
mp 399 400 402
+ 0 6
= 404 1
s 2
s 320
= 407 38
refl 406
law 409
subst 408 2 1 88 410
addS 0 1
law 412
subst 405 406 38 411 413
intro 414
gen 415
mp 398 403 416
mp 4 394 417"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((((0 + 0) = (0 + 0)) → False) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((Nat.succ 0) + 0) = (0 + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((((0 + 0) = ((Nat.succ 0) + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((0 + 0) = (0 + 0)) → False) → False) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((((Nat.succ 0) + 0) = (0 + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((((0 + 0) = ((Nat.succ 0) + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0))))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_magnitude_auto_0041118b77fc7e49
