import IntMoreReplays

namespace V2LcmReplay1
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
imp 20 8
imp 14 21
all 22
imp 23 5
imp 14 24
imp 25 5
imp 26 5
imp 8 27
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
imp 61 36
imp 40 86
all 87
imp 88 29
imp 40 89
imp 90 29
imp 91 29
imp 36 92
mp 91 81 81
intro 94
intro 95
mp 93 81 96
intro 97
dne 98
mp 40 81 81
intro 100
intro 101
mp 90 99 102
intro 103
dne 104
mp 40 85 105
intro 106
gen 107
gen 108
intro 109
gen 110
gen 111
intro 112
= 47 0
imp 114 29
all 115
imp 116 29
= 53 26
imp 118 29
all 119
imp 120 29
* 46 20
= 122 0
spec 119 20 81
* 52 12
= 125 3
* 46 1
* 127 3
* 52 0
* 129 1
= 130 3
* 3 1
= 130 132
refl 128
law 134
subst 133 127 26 81 135
subst 131 27 0 81 136
= 3 130
* 129 3
* 52 13
= 139 140
* 68 1
* 142 3
* 68 20
= 143 144
all 145
spec 24 46 81
spec 146 1 147
spec 141 3 148
subst 138 128 122 149 135
subst 126 128 0 137 150
mp 123 124 151
intro 152
mp 121 81 153
intro 154
gen 155
mp 31 81 156
intro 157
dne 158
mp 117 81 159
intro 160
gen 161
mp 31 81 162
intro 163
dne 164
intro 165
intro 166
gen 167
gen 168
gen 169
mp 45 113 170
intro 171
s 3
* 12 173
* 1 173
* 0 175
= 174 176
imp 22 177
all 178
z
* 20 180
* 3 180
* 1 182
= 181 183
ind 22
* 12 180
= 186 3
= 180 3
* 1 180
* 0 180
= 190 13
= 3 189
mul0 3
law 193
refl 182
law 195
subst 192 182 180 194 196
refl 189
law 198
subst 191 180 182 197 199
= 3 190
mul0 1
law 202
subst 201 189 180 203 199
subst 188 189 183 200 204
mul0 20
law 206
subst 187 180 183 205 207
mp 184 185 208
* 26 0
s 1
* 210 211
= 212 3
+ 19 12
* 210 1
+ 215 210
= 216 3
+ 21 12
* 26 12
+ 219 210
= 220 3
+ 20 1
* 0 222
+ 12 0
* 26 224
= 225 27
* 0 211
= 3 227
mulS 1 3
law 229
refl 175
law 231
subst 228 175 222 230 232
refl 223
law 234
subst 226 222 175 233 235
= 3 225
+ 12 3
* 26 238
+ 219 27
= 239 240
* 46 5
+ 127 47
= 242 243
all 244
spec 17 0 81
spec 245 20 246
spec 241 1 247
subst 237 223 218 248 235
subst 221 223 176 236 249
+ 3 210
= 216 251
refl 214
law 253
subst 252 19 21 81 254
subst 217 218 176 250 255
mulS 12 3
law 257
subst 213 214 176 256 258
intro 259
gen 260
mp 179 209 261
gen 262
gen 263
mp 25 172 264
intro 265
+ 1 173
* 0 267
* 0 173
+ 12 269
= 268 270
imp 15 271
all 272
+ 3 180
* 1 274
+ 20 189
= 275 276
ind 15
+ 1 180
* 0 279
= 280 3
= 12 3
+ 20 180
+ 12 180
= 284 238
refl 283
law 286
subst 285 180 189 204 287
= 3 284
add0 20
law 290
subst 289 283 20 291 287
subst 282 283 276 288 292
= 280 13
add0 3
law 295
refl 275
law 297
subst 294 274 3 296 298
subst 281 20 276 293 299
mp 277 278 300
+ 0 211
* 26 302
= 303 3
s 5
* 0 305
s 2
* 26 307
= 308 3
+ 11 0
* 26 2
+ 311 26
= 312 3
+ 14 0
* 26 1
+ 210 315
+ 316 26
= 317 3
+ 13 0
+ 12 319
+ 315 26
+ 210 321
+ 210 3
= 322 323
* 26 211
= 3 325
mulS 0 3
law 327
refl 269
law 329
subst 326 269 319 328 330
refl 320
law 332
subst 324 319 269 331 333
+ 316 3
+ 315 3
+ 210 336
= 335 337
* 46 26
+ 339 1
+ 340 3
+ 339 5
= 341 342
all 343
spec 9 12 81
spec 344 13 345
spec 338 0 346
subst 318 320 270 334 347
+ 3 26
= 312 349
refl 310
law 351
subst 350 11 14 81 352
subst 313 314 270 348 353
mulS 0 5
law 355
subst 309 310 270 354 356
= 303 27
addS 1 3
law 359
refl 268
law 361
subst 358 267 305 360 362
subst 304 306 270 357 363
intro 364
gen 365
mp 273 301 366
gen 367
gen 368
mp 18 266 369
intro 370
+ 2 173
+ 0 267
= 372 373
imp 7 374
all 375
+ 5 180
+ 1 274
= 377 378
ind 7
+ 2 180
= 381 3
+ 0 3
= 2 383
= 3 279
refl 274
law 386
subst 385 274 3 296 387
refl 5
law 389
subst 384 3 274 388 390
add0 5
law 392
subst 382 5 378 391 393
mp 379 380 394
+ 26 0
+ 396 211
= 397 3
s 4
+ 396 1
s 400
= 401 3
s 6
+ 26 2
s 404
= 405 3
+ 0 305
+ 26 307
+ 26 3
= 408 409
= 3 302
refl 267
law 412
subst 411 267 305 360 413
refl 407
law 415
subst 410 305 267 414 416
= 3 408
addS 0 5
law 419
subst 418 407 403 420 416
subst 406 407 373 417 421
= 401 173
refl 399
law 424
subst 423 4 6 81 425
subst 402 403 373 422 426
addS 2 3
law 428
subst 398 399 373 427 429
intro 430
gen 431
mp 376 395 432
gen 433
gen 434
mp 10 371 435"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n2 * n5) = n4)) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end V2LcmReplay1

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace V2LcmReplay1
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

end V2LcmReplay1
