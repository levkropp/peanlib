import IntMoreReplays

namespace Replay_magnitude_auto_45a1bb4b90f16a40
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
v n0
+ 7 12
= 13 8
imp 14 3
all 15
imp 16 3
imp 11 17
= 8 7
= 1 7
imp 20 3
imp 21 17
s 12
s 23
+ 24 0
s 6
+ 26 12
+ 0 27
= 25 28
= 25 1
imp 30 3
v n1
+ 26 32
+ 0 33
= 13 34
imp 35 3
all 36
imp 37 3
imp 31 38
= 28 25
= 1 25
imp 41 3
imp 42 38
imp 43 3
imp 40 44
imp 45 3
imp 46 3
imp 39 47
imp 48 3
imp 49 3
imp 29 50
imp 51 3
imp 52 3
imp 22 53
imp 54 3
imp 55 3
imp 19 56
imp 57 3
imp 58 3
imp 18 59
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
+ 26 1
= 33 27
imp 34 31
all 35
imp 36 31
imp 32 37
= 27 26
= 29 26
imp 40 31
imp 41 37
s 1
s 43
+ 44 0
s 25
+ 46 1
+ 0 47
= 45 48
= 45 29
imp 50 31
+ 46 5
+ 0 52
= 33 53
imp 54 31
all 55
imp 56 31
imp 51 57
= 48 45
= 29 45
imp 60 31
imp 61 57
imp 62 31
imp 59 63
imp 64 31
imp 65 31
imp 58 66
imp 67 31
imp 68 31
imp 49 69
imp 70 31
imp 71 31
imp 42 72
imp 73 31
imp 74 31
imp 39 75
imp 76 31
imp 77 31
imp 38 78
imp 79 31
imp 80 31
imp 28 81
imp 82 31
= 29 29
imp 84 31
imp 85 31
hyp
intro 87
refl 29
law 89
mp 84 87 90
mp 31 88 91
intro 92
mp 86 87 93
= 26 1
= 1 27
spec 3 25 87
refl 27
law 98
subst 96 27 25 97 99
add0 25
law 101
subst 95 25 27 100 102
mp 28 87 103
+ 26 0
= 105 27
spec 35 0 87
= 105 1
+ 1 0
= 105 109
refl 105
law 111
subst 110 26 25 102 112
subst 108 26 25 102 113
subst 108 25 27 100 114
mp 106 107 115
intro 116
intro 117
mp 38 87 118
= 27 1
= 1 26
refl 26
law 122
subst 121 26 25 102 123
subst 120 25 26 124 97
mp 39 87 125
mp 42 87 118
s 6
+ 128 0
= 129 1
+ 25 1
+ 25 131
= 1 53
= 53 1
+ 0 132
spec 3 132 87
= 53 2
= 52 1
+ 25 25
+ 139 1
= 140 132
+ 25 5
+ 142 1
+ 25 8
= 143 144
all 145
spec 23 25 87
spec 146 25 147
spec 141 1 148
= 52 13
= 1 139
= 139 1
s 26
= 153 43
refl 153
law 155
subst 154 26 25 102 156
addS 25 0
law 158
subst 152 153 46 157 159
refl 139
law 161
subst 151 139 46 160 162
refl 47
law 164
subst 150 46 139 163 165
subst 138 140 132 149 166
refl 48
law 168
subst 137 47 132 167 169
subst 134 135 132 136 170
subst 133 48 132 171 169
+ 132 0
add0 132
law 174
= 129 109
= 128 1
+ 131 25
+ 142 25
= 179 1
+ 1 25
+ 25 181
+ 5 25
+ 25 183
= 184 131
spec 15 1 87
spec 14 25 186
refl 182
law 188
subst 185 181 131 187 189
spec 146 1 147
spec 145 25 191
subst 180 182 132 190 192
s 131
= 1 179
+ 131 0
s 196
+ 142 0
s 198
= 199 43
add0 131
law 201
refl 197
law 203
subst 200 196 131 202 204
addS 131 0
law 206
subst 180 197 194 205 207
refl 178
law 209
subst 195 178 194 208 210
= 128 43
= 6 1
= 1 183
= 183 1
s 109
+ 5 0
s 217
= 218 43
add0 1
law 220
refl 216
law 222
subst 219 109 1 221 223
addS 1 0
law 225
subst 215 216 43 224 226
refl 181
law 228
subst 214 181 43 227 229
subst 213 181 131 187 230
refl 44
law 232
subst 212 43 131 231 233
subst 177 194 178 211 234
subst 177 178 132 193 235
refl 45
law 237
subst 176 44 132 236 238
subst 130 173 132 175 239
subst 130 132 48 172 240
mp 49 87 241
+ 26 131
= 243 48
spec 55 131 87
+ 26 142
= 246 1
+ 1 142
= 246 248
refl 243
law 250
subst 249 26 25 102 251
subst 247 132 48 172 252
mp 244 245 253
intro 254
intro 255
mp 58 87 256
= 1 129
subst 258 45 132 240 238
subst 134 132 45 259 171
mp 59 87 260
mp 62 261 256
intro 262
mp 65 257 263
intro 264
mp 68 242 265
intro 266
mp 71 127 267
intro 268
mp 74 126 269
intro 270
mp 77 119 271
intro 272
mp 80 104 273
intro 274
mp 83 94 275
intro 276
gen 277
intro 278
+ 18 43
+ 5 43
+ 17 281
= 280 282
imp 21 283
all 284
+ 8 0
+ 5 109
= 286 287
ind 21
+ 18 0
= 290 1
+ 17 1
= 18 292
= 1 217
refl 109
law 295
subst 294 109 1 221 296
refl 8
law 298
subst 293 1 109 297 299
add0 8
law 301
subst 291 8 287 300 302
mp 288 289 303
v n3
+ 305 17
+ 306 6
= 307 1
s 19
+ 306 5
s 310
= 311 1
s 20
+ 305 18
s 314
= 315 1
+ 17 9
s 18
+ 305 318
+ 305 1
= 319 320
+ 17 6
= 1 322
addS 5 1
law 324
refl 281
law 326
subst 323 281 9 325 327
refl 317
law 329
subst 321 9 281 328 330
= 1 319
addS 17 8
law 333
subst 332 317 313 334 330
subst 316 317 282 331 335
= 311 43
refl 309
law 338
subst 337 19 20 87 339
subst 312 313 282 336 340
addS 18 1
law 342
subst 308 309 282 341 343
intro 344
gen 345
mp 285 304 346
gen 347
gen 348
mp 24 279 349
intro 350
+ 43 5
= 281 352
imp 14 353
all 354
= 109 2
ind 14
= 217 1
+ 0 5
= 1 359
spec 3 1 87
refl 2
law 362
subst 360 2 1 361 363
subst 358 1 2 364 221
mp 356 357 365
= 322 1
= 318 1
s 13
+ 6 17
= 1 370
spec 11 1 87
spec 10 5 372
refl 352
law 374
subst 371 352 369 373 375
= 318 43
refl 9
law 378
subst 377 8 13 87 379
subst 368 369 352 376 380
subst 367 9 352 381 325
intro 382
gen 383
mp 355 366 384
gen 385
mp 16 351 386
intro 387
+ 6 43
s 281
= 389 390
imp 10 391
all 392
+ 43 0
= 394 216
ind 10
+ 6 0
= 397 1
= 6 43
refl 43
law 400
subst 399 1 109 297 401
add0 43
law 403
subst 398 43 216 402 404
mp 395 396 405
s 17
+ 407 6
= 408 1
s 7
+ 407 5
s 411
= 412 1
s 9
s 318
= 415 43
refl 414
law 417
subst 416 9 281 328 418
= 412 43
refl 410
law 421
subst 420 7 9 87 422
subst 413 414 390 419 423
addS 6 1
law 425
subst 409 410 390 424 426
intro 427
gen 428
mp 393 406 429
gen 430
mp 12 388 431
intro 432
+ 0 43
= 434 43
imp 3 435
all 436
= 29 0
ind 3
add0 0
law 440
mp 438 439 441
+ 0 6
= 443 1
s 2
s 359
= 446 43
refl 445
law 448
subst 447 2 1 87 449
addS 0 1
law 451
subst 444 445 43 450 452
intro 453
gen 454
mp 437 442 455
mp 4 433 456"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((((0 + 0) = (0 + 0)) → False) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((Nat.succ 0) + 0) = (0 + 0)) → False) → ((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((((0 + 0) = ((Nat.succ 0) + 0)) → False) → ((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → ((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → False)) → False)) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → ((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((0 + 0) = (0 + 0)) → False) → False) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((((Nat.succ 0) + 0) = (0 + 0)) → False) → (∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((((0 + 0) = ((Nat.succ 0) + 0)) → False) → (∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → (∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + ((Nat.succ (Nat.succ 0)) + n0))))) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → (∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + ((Nat.succ (Nat.succ 0)) + n0)))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_magnitude_auto_45a1bb4b90f16a40
