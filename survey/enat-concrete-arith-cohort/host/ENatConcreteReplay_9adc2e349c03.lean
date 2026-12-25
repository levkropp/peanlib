import IntMoreReplays

namespace Replay_enatc_subbound_9adc2e349c03
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
v n3
+ 0 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
v n1
= 11 12
imp 13 7
all 14
imp 15 7
imp 13 16
imp 10 17
all 18
all 19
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
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
v n4
v n3
+ 43 44
+ 45 1
= 46 17
bot
imp 47 48
all 49
hyp
+ 43 1
= 52 17
imp 53 48
all 54
imp 55 48
+ 44 1
+ 43 57
+ 43 5
= 58 59
= 57 5
spec 54 1 51
+ 1 59
= 63 37
= 59 17
imp 64 65
v n5
+ 67 17
+ 1 68
= 69 13
= 68 5
imp 70 71
all 72
spec 41 57 51
spec 73 5 74
spec 66 43 75
mp 60 76 51
mp 61 62 77
intro 78
intro 79
+ 67 59
= 81 1
+ 67 43
+ 83 5
= 84 1
= 1 68
refl 59
law 87
subst 86 59 17 51 88
subst 85 17 59 89 51
+ 44 43
+ 1 91
= 1 84
+ 91 1
+ 43 67
+ 95 5
= 96 1
+ 1 43
+ 44 98
+ 43 8
+ 5 52
= 100 101
+ 67 8
+ 67 1
+ 5 104
= 103 105
all 106
spec 29 44 51
spec 107 1 108
spec 102 43 109
+ 44 52
+ 67 5
+ 43 112
= 113 52
+ 1 67
= 104 115
spec 15 43 51
spec 116 1 117
refl 111
law 119
subst 114 52 98 118 120
+ 95 1
+ 43 104
= 122 123
+ 112 1
= 125 103
all 126
spec 23 44 51
spec 127 43 128
spec 124 1 129
subst 97 111 99 121 130
subst 97 99 92 110 131
= 84 13
spec 116 44 117
refl 46
law 135
subst 133 45 91 134 136
subst 85 94 92 132 137
subst 93 46 92 138 136
+ 1 44
+ 43 140
+ 5 43
+ 67 142
= 143 1
+ 1 45
+ 5 83
= 146 8
refl 145
law 148
subst 147 45 91 134 149
v n6
+ 151 8
+ 151 1
+ 5 153
= 152 154
all 155
spec 29 43 51
spec 156 1 157
spec 106 44 158
subst 144 145 92 150 159
= 81 104
= 52 98
spec 15 44 51
spec 162 1 163
refl 58
law 165
subst 161 57 140 164 166
subst 82 141 92 160 167
subst 82 92 46 139 168
subst 82 46 59 90 169
mp 60 80 170
mp 56 51 171
intro 172
gen 173
mp 50 51 174
intro 175
dne 176
intro 177
intro 178
gen 179
gen 180
gen 181
gen 182
intro 183
= 57 25
= 44 17
imp 185 186
= 52 8
= 43 5
imp 188 189
all 190
spec 35 17 51
spec 191 5 192
spec 187 1 193
+ 44 5
= 195 1
+ 5 44
= 197 1
spec 15 1 51
spec 14 5 199
subst 198 13 8 200 51
= 57 140
spec 15 17 51
spec 202 1 203
subst 196 37 8 201 204
mp 31 194 205
intro 206
gen 207
gen 208
gen 209
mp 42 184 210
intro 211
s 1
+ 17 213
+ 5 213
= 214 215
imp 216 32
imp 33 217
all 218
+ 5 0
+ 1 0
= 220 221
= 5 1
imp 222 223
ind 33
= 17 1
+ 17 0
= 227 1
add0 1
law 229
subst 228 221 1 230 51
= 1 227
add0 5
law 233
refl 220
law 235
subst 232 220 5 234 236
subst 226 220 1 231 237
intro 238
mp 224 225 239
s 25
= 241 9
inj 25 8
law 243
s 195
= 245 1
+ 44 6
= 247 1
addS 5 1
law 249
subst 248 215 9 250 51
= 1 247
addS 17 1
law 253
refl 214
law 255
subst 252 214 241 254 256
subst 246 214 9 251 257
mp 242 244 258
mp 31 51 259
intro 260
intro 261
gen 262
mp 219 240 263
gen 264
gen 265
mp 36 212 266
intro 267
+ 44 18
= 269 1
+ 44 17
+ 271 5
= 272 1
+ 5 17
+ 274 1
+ 17 44
+ 276 1
+ 17 57
= 277 278
+ 195 1
+ 44 8
= 280 281
all 282
spec 23 5 51
spec 283 17 284
spec 279 1 285
= 272 13
spec 202 5 203
refl 19
law 289
subst 287 18 274 288 290
subst 273 275 26 286 291
= 1 272
+ 271 1
+ 44 25
= 294 295
+ 59 1
= 297 100
all 298
spec 23 17 51
spec 299 5 300
spec 296 1 301
subst 293 19 20 302 290
subst 270 19 26 292 303
gen 304
gen 305
gen 306
mp 30 268 307
intro 308
+ 18 213
+ 17 215
= 310 311
imp 21 312
all 313
+ 8 0
+ 5 221
= 315 316
ind 21
+ 18 0
= 319 1
= 18 25
= 1 220
refl 221
law 323
subst 322 221 1 230 324
refl 8
law 326
subst 321 1 221 325 327
add0 8
law 329
subst 320 8 316 328 330
mp 317 318 331
+ 271 6
= 333 1
s 19
s 272
= 336 1
s 20
s 269
= 339 1
+ 17 9
s 18
+ 44 342
= 343 57
+ 17 6
= 1 345
refl 215
law 347
subst 346 215 9 250 348
refl 341
law 350
subst 344 9 215 349 351
= 1 343
addS 17 8
law 354
subst 353 341 338 355 351
subst 340 341 311 352 356
= 336 213
refl 335
law 359
subst 358 19 20 51 360
subst 337 338 311 357 361
addS 18 1
law 363
subst 334 335 311 362 364
intro 365
gen 366
mp 314 332 367
gen 368
gen 369
mp 24 309 370
intro 371
+ 213 5
= 215 373
imp 14 374
all 375
= 221 2
ind 14
= 220 1
+ 0 5
= 1 380
spec 3 1 51
refl 2
law 383
subst 381 2 1 382 384
subst 379 1 2 385 230
mp 377 378 386
= 345 1
= 342 1
s 13
+ 6 17
= 1 391
spec 11 1 51
spec 10 5 393
refl 373
law 395
subst 392 373 390 394 396
= 342 213
refl 9
law 399
subst 398 8 13 51 400
subst 389 390 373 397 401
subst 388 9 373 402 250
intro 403
gen 404
mp 376 387 405
gen 406
mp 16 372 407
intro 408
+ 6 213
s 215
= 410 411
imp 10 412
all 413
+ 213 0
s 221
= 415 416
ind 10
+ 6 0
= 419 1
= 6 213
refl 213
law 422
subst 421 1 221 325 423
add0 213
law 425
subst 420 213 416 424 426
mp 417 418 427
s 17
+ 429 6
= 430 1
s 7
+ 429 5
s 433
= 434 1
s 9
s 342
= 437 213
refl 436
law 439
subst 438 9 215 349 440
= 434 213
refl 432
law 443
subst 442 7 9 51 444
subst 435 436 411 441 445
addS 6 1
law 447
subst 431 432 411 446 448
intro 449
gen 450
mp 414 428 451
gen 452
mp 12 409 453
intro 454
+ 0 213
= 456 213
imp 3 457
all 458
+ 0 0
= 460 0
ind 3
add0 0
law 463
mp 461 462 464
+ 0 6
= 466 1
s 2
s 380
= 469 213
refl 468
law 471
subst 470 2 1 51 472
addS 0 1
law 474
subst 467 468 213 473 475
intro 476
gen 477
mp 459 465 478
mp 4 455 479"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 + n1) + n4) = n2) → False)) → False) → (((n0 + n3) = n2) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((n0 + n1) + n4) = n2)) → (((n0 + n3) = n2) → (∃ n4 : Nat, ((n1 + n4) = n3)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatc_subbound_9adc2e349c03
