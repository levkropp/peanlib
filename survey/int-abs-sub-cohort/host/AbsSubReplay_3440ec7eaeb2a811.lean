import IntMoreReplays

namespace Replay_abssub_auto_3440ec7eaeb2a811
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n2
s 5
+ 6 0
v n1
= 7 8
imp 9 3
all 10
imp 11 3
+ 5 1
s 13
+ 14 0
+ 1 8
= 15 16
imp 17 3
all 18
imp 19 3
imp 12 20
imp 20 12
imp 22 3
imp 21 23
imp 24 3
s 1
+ 26 0
= 27 8
imp 28 3
all 29
imp 30 3
+ 1 1
s 32
+ 33 0
+ 6 8
= 34 35
imp 36 3
all 37
imp 38 3
imp 31 39
imp 39 31
imp 41 3
imp 40 42
imp 43 3
imp 44 3
imp 25 45
imp 46 3
imp 4 47
all 48
all 49"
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
= 1 0
bot
imp 25 26
s 1
= 5 28
imp 29 26
all 30
imp 31 26
imp 27 32
all 33
s 0
+ 35 1
= 36 5
imp 37 26
all 38
imp 39 26
+ 0 0
s 41
+ 42 1
s 17
+ 44 5
= 43 45
imp 46 26
all 47
imp 48 26
imp 40 49
imp 49 40
imp 51 26
imp 50 52
imp 53 26
+ 44 1
= 55 5
imp 56 26
all 57
imp 58 26
+ 17 0
s 60
+ 61 1
+ 0 5
= 62 63
imp 64 26
all 65
imp 66 26
imp 59 67
imp 67 59
imp 69 26
imp 68 70
imp 71 26
hyp
v n3
+ 74 0
s 75
+ 76 1
+ 0 17
= 77 78
imp 79 26
all 80
imp 81 26
spec 80 1 73
+ 76 5
= 84 1
s 74
+ 86 5
= 87 1
= 1 78
spec 3 5 73
refl 63
law 91
subst 89 63 5 90 92
subst 88 5 63 93 73
+ 1 17
+ 35 95
= 1 87
+ 35 17
+ 98 1
+ 35 74
+ 100 5
= 101 1
+ 17 1
+ 35 103
+ 74 5
+ 35 105
= 106 36
+ 74 1
+ 1 74
= 108 109
spec 15 17 73
spec 110 1 111
refl 104
law 113
subst 107 103 95 112 114
+ 100 1
+ 35 108
= 116 117
+ 35 5
+ 119 1
+ 35 8
= 120 121
all 122
spec 23 35 73
spec 123 17 124
spec 118 1 125
subst 102 104 96 115 126
= 87 13
= 86 1
+ 17 35
spec 110 35 111
+ 74 35
= 1 132
= 132 1
= 76 28
add0 17
law 136
refl 61
law 138
subst 135 60 17 137 139
addS 17 0
law 141
subst 134 61 44 140 142
refl 130
law 144
subst 133 130 44 143 145
subst 129 130 98 131 146
refl 55
law 148
subst 128 44 98 147 149
subst 88 99 96 127 150
subst 97 55 96 151 149
= 84 13
= 76 1
subst 154 44 130 146 140
subst 154 130 98 131 155
refl 62
law 157
subst 153 61 98 156 158
subst 85 99 96 127 159
subst 85 96 55 152 160
subst 85 55 63 94 161
mp 64 83 162
intro 163
mp 82 73 164
intro 165
gen 166
mp 58 73 167
intro 168
dne 169
intro 170
mp 68 73 171
+ 86 1
= 173 17
imp 174 26
all 175
imp 176 26
spec 175 1 73
subst 85 63 5 90 73
= 1 84
subst 180 62 96 160 158
subst 88 96 62 181 151
subst 88 62 5 179 182
mp 56 178 183
intro 184
mp 177 73 185
intro 186
gen 187
mp 66 73 188
intro 189
dne 190
intro 191
mp 69 172 192
intro 193
mp 72 73 194
+ 42 8
= 196 7
spec 47 8 73
+ 42 18
= 199 1
+ 35 13
= 1 45
= 45 1
+ 98 5
= 204 1
+ 35 18
= 206 36
= 103 95
spec 15 5 73
spec 208 1 209
refl 121
law 211
subst 207 8 13 210 212
= 99 104
spec 123 5 124
spec 214 1 215
subst 205 121 201 213 216
= 45 13
= 44 1
+ 5 35
spec 208 35 209
= 1 130
= 130 1
+ 5 0
s 224
= 61 28
add0 5
law 227
refl 225
law 229
subst 226 224 5 228 230
addS 5 0
law 232
subst 223 225 6 231 233
refl 220
law 235
subst 222 220 6 234 236
subst 219 220 119 221 237
refl 7
law 239
subst 218 6 119 238 240
subst 203 120 201 217 241
subst 202 7 201 242 240
+ 1 18
= 199 244
= 42 28
add0 0
law 247
refl 42
law 249
subst 246 41 0 248 250
refl 196
law 252
subst 245 42 35 251 253
subst 200 121 201 213 254
subst 200 201 7 243 255
mp 197 198 256
intro 257
intro 258
mp 50 73 259
spec 33 1 73
mp 27 261 73
= 36 17
imp 263 26
all 264
imp 265 26
spec 264 1 73
= 119 1
= 1 17
refl 5
law 270
subst 269 5 28 73 271
= 1 6
= 6 1
+ 1 35
spec 15 1 73
spec 14 35 276
= 1 220
= 220 1
+ 1 0
s 280
= 225 28
add0 1
law 283
refl 281
law 285
subst 282 280 1 284 286
addS 1 0
law 288
subst 279 281 28 287 289
refl 275
law 291
subst 278 275 28 290 292
subst 274 275 36 277 293
refl 28
law 295
subst 273 28 36 294 296
subst 268 28 5 272 297
mp 37 267 298
intro 299
mp 266 73 300
intro 301
gen 302
mp 31 262 303
intro 304
dne 305
intro 306
mp 51 260 307
intro 308
mp 54 195 309
intro 310
intro 311
gen 312
gen 313
intro 314
= 28 0
imp 316 26
= 6 28
imp 318 26
all 319
imp 320 26
imp 317 321
imp 33 322
all 323
= 0 0
imp 325 26
= 0 28
imp 327 26
all 328
imp 329 26
imp 326 330
ind 33
refl 0
law 333
mp 325 73 334
intro 335
dne 336
intro 337
mp 331 332 338
= 28 28
spec 319 1 73
mp 340 341 296
intro 342
intro 343
intro 344
gen 345
mp 324 339 346
mp 34 315 347
intro 348
+ 18 28
+ 5 28
+ 17 351
= 350 352
imp 21 353
all 354
+ 8 0
+ 5 280
= 356 357
ind 21
+ 18 0
= 360 1
= 18 103
= 1 224
refl 280
law 364
subst 363 280 1 284 365
refl 8
law 367
subst 362 1 280 366 368
add0 8
law 370
subst 361 8 357 369 371
mp 358 359 372
+ 74 17
+ 374 6
= 375 1
s 19
+ 374 5
s 378
= 379 1
s 20
+ 74 18
s 382
= 383 1
+ 17 9
s 18
+ 74 386
= 387 108
+ 17 6
= 1 389
addS 5 1
law 391
refl 351
law 393
subst 390 351 9 392 394
refl 385
law 396
subst 388 9 351 395 397
= 1 387
addS 17 8
law 400
subst 399 385 381 401 397
subst 384 385 352 398 402
= 379 28
refl 377
law 405
subst 404 19 20 73 406
subst 380 381 352 403 407
addS 18 1
law 409
subst 376 377 352 408 410
intro 411
gen 412
mp 355 373 413
gen 414
gen 415
mp 24 349 416
intro 417
+ 28 5
= 351 419
imp 14 420
all 421
= 280 2
ind 14
= 224 1
= 1 63
spec 3 1 73
refl 2
law 428
subst 426 2 1 427 429
subst 425 1 2 430 284
mp 423 424 431
= 389 1
= 386 1
s 13
+ 6 17
= 1 436
spec 11 1 73
spec 10 5 438
refl 419
law 440
subst 437 419 435 439 441
= 386 28
refl 9
law 444
subst 443 8 13 73 445
subst 434 435 419 442 446
subst 433 9 419 447 392
intro 448
gen 449
mp 422 432 450
gen 451
mp 16 418 452
intro 453
+ 6 28
s 351
= 455 456
imp 10 457
all 458
+ 28 0
= 460 281
ind 10
+ 6 0
= 463 1
subst 318 1 280 366 296
add0 28
law 466
subst 464 28 281 465 467
mp 461 462 468
+ 44 6
= 470 1
s 7
s 45
= 473 1
s 9
s 386
= 476 28
refl 475
law 478
subst 477 9 351 395 479
= 473 28
refl 472
law 482
subst 481 7 9 73 483
subst 474 475 456 480 484
addS 6 1
law 486
subst 471 472 456 485 487
intro 488
gen 489
mp 459 469 490
gen 491
mp 12 454 492
intro 493
+ 0 28
= 495 28
imp 3 496
all 497
= 41 0
ind 3
mp 499 500 248
+ 0 6
= 502 1
s 2
s 63
= 505 28
refl 504
law 507
subst 506 2 1 73 508
addS 0 1
law 510
subst 503 504 28 509 511
intro 512
gen 513
mp 498 501 514
mp 4 494 515"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (n0 + 0)) + n2) = (0 + n1)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ (n0 + 0)) + n2) = (0 + n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ n0) + n1)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ n0) + n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (n0 + 0)) + n2) = (0 + n1)))) ∧ ((∃ n2 : Nat, (((Nat.succ (n0 + 0)) + n2) = (0 + n1))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))) ∧ (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ n0) + n1)))) ∧ ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ n0) + n1))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_abssub_auto_3440ec7eaeb2a811
