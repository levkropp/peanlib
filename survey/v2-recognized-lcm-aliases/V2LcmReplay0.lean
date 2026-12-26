import IntMoreReplays

namespace V2LcmReplay0
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
* 9 1
= 10 3
imp 11 5
all 12
imp 13 5
v n4
* 15 1
= 16 3
imp 17 5
all 18
imp 19 5
imp 14 8
imp 20 21
all 22
imp 23 5
imp 8 24
imp 25 5
imp 26 5
imp 14 27
imp 28 5
imp 29 20
all 30
all 31
imp 8 32
all 33
all 34"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n2
v n1
+ 0 1
v n0
+ 2 3
+ 1 3
+ 0 5
= 4 6
all 7
all 8
all 9
* 0 5
* 0 1
* 0 3
+ 12 13
= 11 14
all 15
all 16
all 17
* 12 3
* 1 3
* 0 20
= 19 21
all 22
all 23
all 24
v n3
* 26 3
= 27 0
bot
imp 28 29
all 30
imp 31 29
= 13 1
imp 33 29
all 34
imp 35 29
= 27 1
imp 37 29
all 38
imp 39 29
imp 36 40
imp 32 41
all 42
all 43
all 44
v n4
* 46 3
= 47 26
imp 48 29
all 49
imp 50 29
v n5
* 52 3
= 53 46
imp 54 29
all 55
imp 56 29
= 47 1
imp 58 29
all 59
imp 60 29
= 53 1
imp 62 29
all 63
imp 64 29
imp 61 65
imp 57 66
v n6
* 68 3
= 69 0
imp 70 29
all 71
imp 72 29
= 69 1
imp 74 29
all 75
imp 76 29
imp 36 77
imp 73 78
all 79
hyp
spec 44 26 81
spec 80 0 82
spec 67 3 83
mp 51 84 81
imp 40 36
imp 61 86
all 87
imp 88 29
imp 36 89
imp 90 29
imp 91 29
imp 40 92
mp 40 81 81
intro 94
intro 95
mp 93 81 96
intro 97
dne 98
mp 40 85 99
intro 100
gen 101
gen 102
intro 103
gen 104
gen 105
intro 106
= 47 0
imp 108 29
all 109
imp 110 29
= 53 26
imp 112 29
all 113
imp 114 29
* 46 20
= 116 0
spec 113 20 81
* 52 12
= 119 3
* 46 1
* 121 3
* 52 0
* 123 1
= 124 3
* 3 1
= 124 126
refl 122
law 128
subst 127 121 26 81 129
subst 125 27 0 81 130
= 3 124
* 123 3
* 52 13
= 133 134
* 68 1
* 136 3
* 68 20
= 137 138
all 139
spec 24 46 81
spec 140 1 141
spec 135 3 142
subst 132 122 116 143 129
subst 120 122 0 131 144
mp 117 118 145
intro 146
mp 115 81 147
intro 148
gen 149
mp 31 81 150
intro 151
dne 152
mp 111 81 153
intro 154
gen 155
mp 31 81 156
intro 157
dne 158
intro 159
intro 160
gen 161
gen 162
gen 163
mp 45 107 164
intro 165
s 3
* 12 167
* 1 167
* 0 169
= 168 170
imp 22 171
all 172
z
* 20 174
* 3 174
* 1 176
= 175 177
ind 22
* 12 174
= 180 3
= 174 3
* 1 174
* 0 174
= 184 13
= 3 183
mul0 3
law 187
refl 176
law 189
subst 186 176 174 188 190
refl 183
law 192
subst 185 174 176 191 193
= 3 184
mul0 1
law 196
subst 195 183 174 197 193
subst 182 183 177 194 198
mul0 20
law 200
subst 181 174 177 199 201
mp 178 179 202
* 26 0
s 1
* 204 205
= 206 3
+ 19 12
* 204 1
+ 209 204
= 210 3
+ 21 12
* 26 12
+ 213 204
= 214 3
+ 20 1
* 0 216
+ 12 0
* 26 218
= 219 27
* 0 205
= 3 221
mulS 1 3
law 223
refl 169
law 225
subst 222 169 216 224 226
refl 217
law 228
subst 220 216 169 227 229
= 3 219
+ 12 3
* 26 232
+ 213 27
= 233 234
* 46 5
+ 121 47
= 236 237
all 238
spec 17 0 81
spec 239 20 240
spec 235 1 241
subst 231 217 212 242 229
subst 215 217 170 230 243
+ 3 204
= 210 245
refl 208
law 247
subst 246 19 21 81 248
subst 211 212 170 244 249
mulS 12 3
law 251
subst 207 208 170 250 252
intro 253
gen 254
mp 173 203 255
gen 256
gen 257
mp 25 166 258
intro 259
+ 1 167
* 0 261
* 0 167
+ 12 263
= 262 264
imp 15 265
all 266
+ 3 174
* 1 268
+ 20 183
= 269 270
ind 15
+ 1 174
* 0 273
= 274 3
= 12 3
+ 20 174
+ 12 174
= 278 232
refl 277
law 280
subst 279 174 183 198 281
= 3 278
add0 20
law 284
subst 283 277 20 285 281
subst 276 277 270 282 286
= 274 13
add0 3
law 289
refl 269
law 291
subst 288 268 3 290 292
subst 275 20 270 287 293
mp 271 272 294
+ 0 205
* 26 296
= 297 3
s 5
* 0 299
s 2
* 26 301
= 302 3
+ 11 0
* 26 2
+ 305 26
= 306 3
+ 14 0
* 26 1
+ 204 309
+ 310 26
= 311 3
+ 13 0
+ 12 313
+ 309 26
+ 204 315
+ 204 3
= 316 317
* 26 205
= 3 319
mulS 0 3
law 321
refl 263
law 323
subst 320 263 313 322 324
refl 314
law 326
subst 318 313 263 325 327
+ 310 3
+ 309 3
+ 204 330
= 329 331
* 46 26
+ 333 1
+ 334 3
+ 333 5
= 335 336
all 337
spec 9 12 81
spec 338 13 339
spec 332 0 340
subst 312 314 264 328 341
+ 3 26
= 306 343
refl 304
law 345
subst 344 11 14 81 346
subst 307 308 264 342 347
mulS 0 5
law 349
subst 303 304 264 348 350
= 297 27
addS 1 3
law 353
refl 262
law 355
subst 352 261 299 354 356
subst 298 300 264 351 357
intro 358
gen 359
mp 267 295 360
gen 361
gen 362
mp 18 260 363
intro 364
+ 2 167
+ 0 261
= 366 367
imp 7 368
all 369
+ 5 174
+ 1 268
= 371 372
ind 7
+ 2 174
= 375 3
+ 0 3
= 2 377
= 3 273
refl 268
law 380
subst 379 268 3 290 381
refl 5
law 383
subst 378 3 268 382 384
add0 5
law 386
subst 376 5 372 385 387
mp 373 374 388
+ 26 0
+ 390 205
= 391 3
s 4
+ 390 1
s 394
= 395 3
s 6
+ 26 2
s 398
= 399 3
+ 0 299
+ 26 301
+ 26 3
= 402 403
= 3 296
refl 261
law 406
subst 405 261 299 354 407
refl 401
law 409
subst 404 299 261 408 410
= 3 402
addS 0 5
law 413
subst 412 401 397 414 410
subst 400 401 367 411 415
= 395 167
refl 393
law 418
subst 417 4 6 81 419
subst 396 397 367 416 420
addS 2 3
law 422
subst 392 393 367 421 423
intro 424
gen 425
mp 370 389 426
gen 427
gen 428
mp 10 365 429"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 * n5) = n4)) → ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end V2LcmReplay0

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace V2LcmReplay0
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

end V2LcmReplay0
