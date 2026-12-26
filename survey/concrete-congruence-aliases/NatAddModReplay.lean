import IntMoreReplays

namespace NatAddModReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
v n3
* 0 1
v n2
+ 2 3
v n1
* 0 5
+ 4 6
v n0
* 0 8
+ 3 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
imp 15 12
all 16
imp 17 12
all 18
all 19
all 20"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
v n3
* 44 17
+ 45 5
* 44 0
+ 46 47
* 44 1
+ 5 49
= 48 50
bot
imp 51 52
all 53
imp 54 52
v n4
* 56 44
+ 57 17
* 56 5
+ 58 59
* 56 1
+ 17 61
= 60 62
imp 63 52
all 64
imp 65 52
imp 66 52
hyp
spec 67 0 68
* 17 5
+ 70 1
* 17 0
+ 71 72
+ 1 70
= 73 74
spec 53 5 68
= 48 1
* 5 17
+ 1 78
+ 5 45
= 1 80
= 80 8
* 1 44
= 49 83
spec 42 17 68
spec 84 5 85
refl 74
law 87
subst 82 70 78 86 88
subst 81 74 79 89 88
+ 79 0
add0 79
law 92
+ 79 72
* 17 44
+ 5 95
+ 96 47
+ 96 1
= 97 98
mul0 17
law 100
refl 94
law 102
subst 99 72 0 101 103
+ 1 47
= 48 105
= 46 1
+ 78 1
+ 95 1
+ 1 95
= 109 110
spec 15 78 68
spec 111 1 112
= 46 13
refl 71
law 115
subst 114 70 78 86 116
subst 107 108 79 113 117
refl 73
law 119
subst 106 71 79 118 120
subst 77 94 91 104 121
subst 77 91 79 93 122
subst 77 79 74 90 123
mp 75 76 124
intro 125
mp 55 69 126
intro 127
gen 128
gen 129
gen 130
intro 131
s 1
* 5 133
* 133 5
= 134 135
imp 41 136
all 137
* 1 0
= 139 31
ind 41
* 5 0
= 142 1
* 0 5
= 1 144
spec 32 1 68
refl 31
law 147
subst 145 31 0 146 148
mul0 1
law 150
subst 143 0 31 149 151
mp 140 141 152
* 17 6
= 154 1
+ 35 5
+ 70 17
= 157 1
+ 40 5
* 6 17
= 1 160
spec 38 1 68
spec 37 5 162
refl 135
law 164
subst 161 135 159 163 165
+ 1 17
= 157 167
refl 156
law 169
subst 168 35 40 68 170
subst 158 159 135 166 171
mulS 5 1
law 173
subst 155 156 135 172 174
intro 175
gen 176
mp 138 153 177
gen 178
mp 43 132 179
intro 180
* 6 133
+ 134 133
= 182 183
imp 37 184
all 185
* 133 0
+ 139 0
= 187 188
ind 37
* 6 0
= 191 1
= 0 1
+ 142 0
= 1 194
add0 139
law 196
refl 188
law 198
subst 195 188 139 197 199
= 1 142
refl 139
law 202
subst 201 139 0 151 203
subst 193 139 188 200 204
mul0 133
law 206
subst 192 0 188 205 207
mp 189 190 208
s 17
* 210 6
= 211 1
+ 34 6
* 210 5
+ 214 210
= 215 1
+ 36 6
+ 70 5
+ 218 210
= 219 1
+ 36 5
s 221
+ 218 17
s 223
= 224 1
+ 156 1
s 226
+ 157 5
s 228
= 229 1
+ 156 133
+ 157 6
+ 1 6
= 232 233
= 1 154
refl 134
law 236
subst 235 134 156 174 237
refl 231
law 239
subst 234 156 134 238 240
= 1 232
addS 156 1
law 243
subst 242 231 227 244 240
subst 230 231 183 241 245
= 224 133
+ 218 1
+ 71 5
= 248 249
+ 46 1
+ 45 1
+ 252 5
= 251 253
all 254
spec 29 35 68
spec 255 1 256
spec 250 5 257
refl 222
law 259
subst 247 221 226 258 260
subst 225 227 183 246 261
addS 36 5
law 263
subst 220 222 183 262 264
+ 1 210
= 215 266
refl 213
law 268
subst 267 34 36 68 269
subst 216 217 183 265 270
mulS 6 1
law 272
subst 212 213 183 271 273
intro 274
gen 275
mp 186 209 276
gen 277
mp 39 181 278
intro 279
* 0 133
= 281 0
imp 32 282
all 283
* 0 0
= 285 0
ind 32
mul0 0
law 288
mp 286 287 289
* 0 6
= 291 1
+ 31 0
+ 144 0
= 294 1
add0 31
law 296
subst 295 31 0 68 297
mulS 0 1
law 299
subst 292 293 0 298 300
intro 301
gen 302
mp 284 290 303
mp 33 280 304
intro 305
+ 44 17
+ 307 5
= 308 1
+ 44 18
= 310 1
+ 17 13
+ 44 5
+ 313 17
= 1 314
+ 313 1
+ 44 8
= 316 317
+ 56 5
+ 319 1
+ 56 8
= 320 321
all 322
spec 23 17 68
spec 323 1 324
spec 318 5 325
refl 26
law 327
subst 315 26 312 326 328
+ 44 1
= 310 330
= 25 167
spec 15 5 68
spec 332 1 333
refl 20
law 335
subst 331 8 13 334 336
subst 311 312 26 329 337
+ 307 1
+ 44 25
= 339 340
spec 323 5 324
spec 341 1 342
subst 309 20 26 338 343
gen 344
gen 345
gen 346
mp 30 306 347
intro 348
+ 18 133
+ 5 133
+ 17 351
= 350 352
imp 21 353
all 354
+ 8 0
+ 1 0
+ 5 357
= 356 358
ind 21
+ 18 0
= 361 1
= 18 25
+ 5 0
= 1 364
add0 1
law 366
refl 357
law 368
subst 365 357 1 367 369
refl 8
law 371
subst 363 1 357 370 372
add0 8
law 374
subst 362 8 358 373 375
mp 359 360 376
+ 307 6
= 378 1
s 19
s 308
= 381 1
s 20
s 310
= 384 1
+ 17 9
s 18
+ 44 387
= 388 330
+ 17 6
= 1 390
addS 5 1
law 392
refl 351
law 394
subst 391 351 9 393 395
refl 386
law 397
subst 389 9 351 396 398
= 1 388
addS 17 8
law 401
subst 400 386 383 402 398
subst 385 386 352 399 403
= 381 133
refl 380
law 406
subst 405 19 20 68 407
subst 382 383 352 404 408
addS 18 1
law 410
subst 379 380 352 409 411
intro 412
gen 413
mp 355 377 414
gen 415
gen 416
mp 24 349 417
intro 418
+ 133 5
= 351 420
imp 14 421
all 422
= 357 2
ind 14
= 364 1
+ 0 5
= 1 427
spec 3 1 68
refl 2
law 430
subst 428 2 1 429 431
subst 426 1 2 432 367
mp 424 425 433
= 390 1
= 387 1
s 13
+ 6 17
= 1 438
spec 11 1 68
spec 10 5 440
refl 420
law 442
subst 439 420 437 441 443
= 387 133
refl 9
law 446
subst 445 8 13 68 447
subst 436 437 420 444 448
subst 435 9 420 449 393
intro 450
gen 451
mp 423 434 452
gen 453
mp 16 419 454
intro 455
+ 6 133
s 351
= 457 458
imp 10 459
all 460
+ 133 0
s 357
= 462 463
ind 10
+ 6 0
= 466 1
= 6 133
refl 133
law 469
subst 468 1 357 370 470
add0 133
law 472
subst 467 133 463 471 473
mp 464 465 474
+ 210 6
= 476 1
s 7
+ 210 5
s 479
= 480 1
s 9
s 387
= 483 133
refl 482
law 485
subst 484 9 351 396 486
= 480 133
refl 478
law 489
subst 488 7 9 68 490
subst 481 482 458 487 491
addS 6 1
law 493
subst 477 478 458 492 494
intro 495
gen 496
mp 461 475 497
gen 498
mp 12 456 499
intro 500
+ 0 133
= 502 133
imp 3 503
all 504
+ 0 0
= 506 0
ind 3
add0 0
law 509
mp 507 508 510
+ 0 6
= 512 1
s 2
s 427
= 515 133
refl 514
law 517
subst 516 2 1 68 518
addS 0 1
law 520
subst 513 514 133 519 521
intro 522
gen 523
mp 505 511 524
mp 4 501 525"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((n0 * n1) + n2) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n0 * n1) + n2) + (n0 * n3)) = (n2 + (n0 * n4)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end NatAddModReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace NatAddModReplay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end NatAddModReplay
