import IntMoreReplays

namespace Replay_gcdint_auto_9c0b040f13e1d440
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
* 3 1
v n4
= 9 10
imp 11 5
all 12
imp 13 5
= 9 0
imp 15 5
all 16
imp 17 5
z
s 19
= 1 20
imp 18 21
imp 14 22
all 23
v n3
= 9 25
imp 26 5
all 27
imp 28 5
imp 29 21
imp 14 30
all 31
imp 24 32
imp 8 33
all 34
all 35
all 36"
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
= 20 0
imp 46 29
all 47
imp 48 29
v n4
= 20 50
imp 51 29
all 52
imp 53 29
v n5
= 20 55
imp 56 29
all 57
imp 58 29
= 20 26
imp 60 29
all 61
imp 62 29
z
s 64
= 3 65
imp 63 66
imp 59 67
hyp
spec 68 3 69
mp 54 70 69
= 13 50
imp 72 29
all 73
imp 74 29
* 50 3
= 76 1
imp 77 29
all 78
imp 79 29
imp 80 36
imp 75 81
spec 44 3 69
spec 43 0 83
spec 82 1 84
mp 63 85 69
mp 32 86 69
mp 49 71 87
intro 88
intro 89
gen 90
intro 91
intro 92
gen 93
gen 94
gen 95
intro 96
= 76 0
imp 98 29
all 99
imp 100 29
* 55 3
= 102 26
imp 103 29
all 104
imp 105 29
* 50 20
= 107 0
spec 104 20 69
* 55 12
= 110 3
* 50 1
* 112 3
* 55 0
* 114 1
= 115 3
* 3 1
= 115 117
refl 113
law 119
subst 118 112 26 69 120
subst 116 27 0 69 121
= 3 115
* 114 3
* 55 13
= 124 125
v n6
* 127 1
* 128 3
* 127 20
= 129 130
all 131
spec 24 50 69
spec 132 1 133
spec 126 3 134
subst 123 113 107 135 120
subst 111 113 0 122 136
mp 108 109 137
intro 138
mp 106 69 139
intro 140
gen 141
mp 31 69 142
intro 143
dne 144
mp 101 69 145
intro 146
gen 147
mp 31 69 148
intro 149
dne 150
intro 151
intro 152
gen 153
gen 154
gen 155
mp 45 97 156
intro 157
s 3
* 12 159
* 1 159
* 0 161
= 160 162
imp 22 163
all 164
* 20 64
* 3 64
* 1 167
= 166 168
ind 22
* 12 64
= 171 3
= 64 3
* 1 64
* 0 64
= 175 13
= 3 174
mul0 3
law 178
refl 167
law 180
subst 177 167 64 179 181
refl 174
law 183
subst 176 64 167 182 184
= 3 175
mul0 1
law 187
subst 186 174 64 188 184
subst 173 174 168 185 189
mul0 20
law 191
subst 172 64 168 190 192
mp 169 170 193
* 26 0
s 1
* 195 196
= 197 3
+ 19 12
* 195 1
+ 200 195
= 201 3
+ 21 12
* 26 12
+ 204 195
= 205 3
+ 20 1
* 0 207
+ 12 0
* 26 209
= 210 27
* 0 196
= 3 212
mulS 1 3
law 214
refl 161
law 216
subst 213 161 207 215 217
refl 208
law 219
subst 211 207 161 218 220
= 3 210
+ 12 3
* 26 223
+ 204 27
= 224 225
* 50 5
+ 112 76
= 227 228
all 229
spec 17 0 69
spec 230 20 231
spec 226 1 232
subst 222 208 203 233 220
subst 206 208 162 221 234
+ 3 195
= 201 236
refl 199
law 238
subst 237 19 21 69 239
subst 202 203 162 235 240
mulS 12 3
law 242
subst 198 199 162 241 243
intro 244
gen 245
mp 165 194 246
gen 247
gen 248
mp 25 158 249
intro 250
+ 1 159
* 0 252
* 0 159
+ 12 254
= 253 255
imp 15 256
all 257
+ 3 64
* 1 259
+ 20 174
= 260 261
ind 15
+ 1 64
* 0 264
= 265 3
= 12 3
+ 20 64
+ 12 64
= 269 223
refl 268
law 271
subst 270 64 174 189 272
= 3 269
add0 20
law 275
subst 274 268 20 276 272
subst 267 268 261 273 277
= 265 13
add0 3
law 280
refl 260
law 282
subst 279 259 3 281 283
subst 266 20 261 278 284
mp 262 263 285
+ 0 196
* 26 287
= 288 3
s 5
* 0 290
s 2
* 26 292
= 293 3
+ 11 0
* 26 2
+ 296 26
= 297 3
+ 14 0
* 26 1
+ 195 300
+ 301 26
= 302 3
+ 13 0
+ 12 304
+ 300 26
+ 195 306
+ 195 3
= 307 308
* 26 196
= 3 310
mulS 0 3
law 312
refl 254
law 314
subst 311 254 304 313 315
refl 305
law 317
subst 309 304 254 316 318
+ 301 3
+ 300 3
+ 195 321
= 320 322
* 50 26
+ 324 1
+ 325 3
+ 324 5
= 326 327
all 328
spec 9 12 69
spec 329 13 330
spec 323 0 331
subst 303 305 255 319 332
+ 3 26
= 297 334
refl 295
law 336
subst 335 11 14 69 337
subst 298 299 255 333 338
mulS 0 5
law 340
subst 294 295 255 339 341
= 288 27
addS 1 3
law 344
refl 253
law 346
subst 343 252 290 345 347
subst 289 291 255 342 348
intro 349
gen 350
mp 258 286 351
gen 352
gen 353
mp 18 251 354
intro 355
+ 2 159
+ 0 252
= 357 358
imp 7 359
all 360
+ 5 64
+ 1 259
= 362 363
ind 7
+ 2 64
= 366 3
+ 0 3
= 2 368
= 3 264
refl 259
law 371
subst 370 259 3 281 372
refl 5
law 374
subst 369 3 259 373 375
add0 5
law 377
subst 367 5 363 376 378
mp 364 365 379
+ 26 0
+ 381 196
= 382 3
s 4
+ 381 1
s 385
= 386 3
s 6
+ 26 2
s 389
= 390 3
+ 0 290
+ 26 292
+ 26 3
= 393 394
= 3 287
refl 252
law 397
subst 396 252 290 345 398
refl 392
law 400
subst 395 290 252 399 401
= 3 393
addS 0 5
law 404
subst 403 392 388 405 401
subst 391 392 358 402 406
= 386 159
refl 384
law 409
subst 408 4 6 69 410
subst 387 388 358 407 411
addS 2 3
law 413
subst 383 384 358 412 414
intro 415
gen 416
mp 361 380 417
gen 418
gen 419
mp 10 356 420"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_gcdint_auto_9c0b040f13e1d440
