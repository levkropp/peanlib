import IntMoreReplays

namespace Replay_enatl_succshift_fd06771f2459
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 0
+ 9 1
s 3
= 10 11
imp 12 5
all 13
imp 14 5
imp 8 15
imp 15 8
imp 17 5
imp 16 18
imp 19 5
all 20
all 21"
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
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
s 17
+ 37 1
= 38 6
bot
imp 39 40
all 41
imp 42 40
= 25 5
imp 44 40
all 45
imp 46 40
imp 43 47
imp 47 43
hyp
v n3
s 51
+ 52 1
= 53 37
imp 54 40
all 55
imp 56 40
spec 55 1 50
+ 52 5
= 59 1
s 25
+ 51 5
s 62
s 1
= 63 64
refl 61
law 66
subst 65 25 5 50 67
s 0
+ 1 17
+ 69 70
= 1 63
= 63 1
+ 70 69
+ 5 51
+ 75 69
= 76 1
+ 69 17
+ 1 78
+ 69 1
+ 5 80
+ 69 8
= 81 82
spec 29 1 50
spec 28 69 84
spec 83 17 85
+ 17 69
+ 1 87
+ 51 69
+ 5 89
= 90 8
+ 51 1
+ 1 51
= 92 93
spec 15 17 50
spec 94 69 95
refl 88
law 97
subst 91 87 78 96 98
+ 75 1
+ 5 92
= 100 101
spec 23 1 50
spec 22 17 103
spec 102 69 104
subst 77 88 79 99 105
subst 77 79 71 86 106
s 70
= 1 76
+ 70 0
s 110
+ 75 0
s 112
= 113 64
add0 70
law 115
refl 111
law 117
subst 114 110 70 116 118
addS 70 0
law 120
subst 77 111 108 119 121
refl 74
law 123
subst 109 74 108 122 124
spec 94 1 95
subst 65 25 70 126 67
subst 73 108 74 125 127
subst 73 74 71 107 128
subst 72 61 71 129 67
+ 78 1
+ 69 51
+ 132 5
= 133 1
+ 69 25
+ 69 62
= 136 80
refl 135
law 138
subst 137 25 70 126 139
+ 132 1
+ 69 92
= 141 142
+ 69 5
+ 144 1
= 145 82
all 146
spec 23 69 50
spec 147 17 148
spec 143 1 149
subst 134 135 71 140 150
= 59 13
= 52 1
= 1 89
= 89 1
+ 17 0
s 156
+ 51 0
s 158
= 159 64
add0 17
law 161
refl 157
law 163
subst 160 156 17 162 164
addS 17 0
law 166
subst 155 157 37 165 167
refl 87
law 169
subst 154 87 37 168 170
subst 153 87 78 96 171
refl 38
law 173
subst 152 37 78 172 174
subst 60 131 71 151 175
subst 60 71 61 130 176
subst 60 61 6 68 177
mp 39 58 178
intro 179
mp 57 50 180
intro 181
gen 182
mp 46 50 183
intro 184
dne 185
intro 186
mp 49 50 187
= 92 17
imp 189 40
all 190
imp 191 40
+ 25 69
+ 5 69
= 193 194
spec 190 1 50
+ 62 1
= 197 25
= 62 17
imp 198 199
v n4
+ 201 17
+ 202 1
= 203 8
= 202 5
imp 204 205
all 206
spec 35 25 50
spec 207 5 208
spec 200 69 209
mp 195 210 50
mp 44 196 211
intro 212
intro 213
+ 62 69
= 215 1
= 37 1
= 1 87
= 25 70
spec 15 5 50
spec 219 69 220
refl 194
law 222
subst 218 194 144 221 223
= 87 1
+ 5 0
s 226
= 157 64
add0 5
law 229
refl 227
law 231
subst 228 226 5 230 232
addS 5 0
law 234
subst 225 227 6 233 235
subst 218 194 6 236 223
subst 217 194 144 221 237
subst 217 144 194 224 238
subst 60 6 194 239 50
= 1 59
subst 241 38 71 176 174
+ 1 69
= 215 243
refl 193
law 245
subst 244 25 70 126 246
subst 216 74 71 107 247
subst 216 71 38 242 248
subst 216 38 194 240 249
mp 195 214 250
mp 192 50 251
intro 252
gen 253
mp 42 50 254
intro 255
dne 256
intro 257
mp 48 188 258
intro 259
gen 260
gen 261
intro 262
+ 17 64
+ 5 64
= 264 265
imp 266 32
imp 33 267
all 268
+ 1 0
= 226 270
= 5 1
imp 271 272
ind 33
= 17 1
= 156 1
add0 1
law 277
subst 276 270 1 278 50
= 1 156
refl 226
law 281
subst 280 226 5 230 282
subst 275 226 1 279 283
intro 284
mp 273 274 285
= 61 9
inj 25 8
law 288
+ 51 6
= 290 1
addS 5 1
law 292
subst 291 265 9 293 50
= 1 290
addS 17 1
law 296
refl 264
law 298
subst 295 264 61 297 299
subst 73 264 9 294 300
mp 287 289 301
mp 31 50 302
intro 303
intro 304
gen 305
mp 269 286 306
gen 307
gen 308
mp 36 263 309
intro 310
+ 51 18
= 312 1
+ 51 17
+ 314 5
= 315 1
+ 5 17
+ 317 1
+ 17 51
+ 319 1
+ 17 92
= 320 321
+ 51 8
= 197 323
all 324
spec 23 5 50
spec 325 17 326
spec 322 1 327
= 315 13
spec 94 5 95
refl 19
law 331
subst 329 18 317 330 332
subst 316 318 26 328 333
= 1 315
+ 314 1
+ 51 25
= 336 337
+ 201 5
+ 339 1
+ 201 8
= 340 341
all 342
spec 23 17 50
spec 343 5 344
spec 338 1 345
subst 335 19 20 346 332
subst 313 19 26 334 347
gen 348
gen 349
gen 350
mp 30 311 351
intro 352
+ 18 64
+ 17 265
= 354 355
imp 21 356
all 357
+ 8 0
+ 5 270
= 359 360
ind 21
+ 18 0
= 363 1
= 18 25
= 1 226
refl 270
law 367
subst 366 270 1 278 368
refl 8
law 370
subst 365 1 270 369 371
add0 8
law 373
subst 364 8 360 372 374
mp 361 362 375
+ 314 6
= 377 1
s 19
s 315
= 380 1
s 20
s 312
= 383 1
+ 17 9
s 18
+ 51 386
= 387 92
+ 17 6
= 1 389
refl 265
law 391
subst 390 265 9 293 392
refl 385
law 394
subst 388 9 265 393 395
= 1 387
addS 17 8
law 398
subst 397 385 382 399 395
subst 384 385 355 396 400
= 380 64
refl 379
law 403
subst 402 19 20 50 404
subst 381 382 355 401 405
addS 18 1
law 407
subst 378 379 355 406 408
intro 409
gen 410
mp 358 376 411
gen 412
gen 413
mp 24 353 414
intro 415
+ 64 5
= 265 417
imp 14 418
all 419
= 270 2
ind 14
= 226 1
+ 0 5
= 1 424
spec 3 1 50
refl 2
law 427
subst 425 2 1 426 428
subst 423 1 2 429 278
mp 421 422 430
= 389 1
= 386 1
s 13
+ 6 17
= 1 435
spec 11 1 50
spec 10 5 437
refl 417
law 439
subst 436 417 434 438 440
= 386 64
refl 9
law 443
subst 442 8 13 50 444
subst 433 434 417 441 445
subst 432 9 417 446 293
intro 447
gen 448
mp 420 431 449
gen 450
mp 16 416 451
intro 452
+ 6 64
s 265
= 454 455
imp 10 456
all 457
+ 64 0
s 270
= 459 460
ind 10
+ 6 0
= 463 1
= 6 64
refl 64
law 466
subst 465 1 270 369 467
add0 64
law 469
subst 464 64 460 468 470
mp 461 462 471
+ 37 6
= 473 1
s 7
+ 37 5
s 476
= 477 1
s 9
s 386
= 480 64
refl 479
law 482
subst 481 9 265 393 483
= 477 64
refl 475
law 486
subst 485 7 9 50 487
subst 478 479 455 484 488
addS 6 1
law 490
subst 474 475 455 489 491
intro 492
gen 493
mp 458 472 494
gen 495
mp 12 453 496
intro 497
+ 0 64
= 499 64
imp 3 500
all 501
+ 0 0
= 503 0
ind 3
add0 0
law 506
mp 504 505 507
+ 0 6
= 509 1
s 2
s 424
= 512 64
refl 511
law 514
subst 513 2 1 50 515
addS 0 1
law 517
subst 510 511 64 516 518
intro 519
gen 520
mp 502 508 521
mp 4 498 522"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatl_succshift_fd06771f2459
