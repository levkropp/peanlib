import IntMoreReplays

namespace Replay_enatc_selfmul_225bda567cee
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
+ 0 1
v n2
s 3
* 0 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
all 10
all 11"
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
* 1 25
= 26 1
all 27
* 17 8
* 17 5
* 17 1
+ 30 31
= 29 32
all 33
all 34
all 35
* 1 5
+ 1 37
* 1 6
= 38 39
s 17
* 5 41
= 8 42
bot
imp 43 44
hyp
spec 45 37 46
= 1 42
= 42 1
+ 25 5
* 1 50
+ 25 17
* 5 52
= 53 1
+ 26 37
* 5 25
* 5 17
+ 56 57
+ 1 57
= 58 59
spec 27 1 46
refl 55
law 62
subst 60 26 1 61 63
+ 25 1
* 5 65
* 5 1
+ 56 67
= 66 68
spec 35 1 46
spec 34 25 70
spec 69 5 71
subst 54 55 38 64 72
= 42 67
= 41 1
+ 5 25
+ 17 1
+ 1 17
= 77 78
spec 15 5 46
spec 79 25 80
+ 17 25
= 1 82
= 82 1
+ 5 0
s 85
+ 17 0
s 87
s 1
= 88 89
add0 5
law 91
refl 86
law 93
subst 90 85 5 92 94
addS 5 0
law 96
subst 84 86 6 95 97
refl 76
law 99
subst 83 76 6 98 100
subst 75 76 50 81 101
refl 39
law 103
subst 74 6 50 102 104
subst 49 51 38 73 105
subst 48 39 38 106 104
mp 40 47 107
intro 108
gen 109
gen 110
intro 111
+ 5 89
* 17 113
* 17 89
+ 30 115
= 114 116
imp 33 117
all 118
+ 1 0
* 5 120
* 5 0
+ 67 122
= 121 123
ind 33
* 17 85
= 126 1
= 30 1
+ 67 0
+ 30 0
+ 30 1
= 130 131
* 17 0
= 1 133
mul0 5
law 135
refl 122
law 137
subst 134 122 0 136 138
refl 129
law 140
subst 132 0 122 139 141
= 1 130
add0 67
law 144
subst 143 129 67 145 141
subst 128 129 123 142 146
= 126 31
add0 1
law 149
refl 121
law 151
subst 148 120 1 150 152
subst 127 67 123 147 153
mp 124 125 154
v n3
+ 17 6
* 156 157
= 158 1
* 17 9
s 18
* 156 161
= 162 1
+ 29 17
* 156 18
+ 165 156
= 166 1
+ 32 17
* 156 17
* 156 5
+ 169 170
+ 171 156
= 172 1
+ 31 17
+ 30 174
+ 170 156
+ 169 176
+ 169 1
= 177 178
* 156 6
= 1 180
mulS 17 1
law 182
refl 115
law 184
subst 181 115 174 183 185
refl 175
law 187
subst 179 174 115 186 188
+ 171 1
+ 170 1
+ 169 191
= 190 192
v n4
* 194 156
+ 195 5
+ 196 1
+ 195 8
= 197 198
all 199
spec 23 30 46
spec 200 31 201
spec 193 17 202
subst 173 175 116 189 203
+ 1 156
= 166 205
refl 164
law 207
subst 206 29 32 46 208
subst 167 168 116 204 209
mulS 17 8
law 211
subst 163 164 116 210 212
* 156 1
= 158 214
addS 5 1
law 216
refl 114
law 218
subst 215 113 9 217 219
subst 159 160 116 213 220
intro 221
gen 222
mp 119 155 223
gen 224
gen 225
mp 36 112 226
intro 227
= 56 1
* 1 0
+ 230 1
+ 122 5
= 232 1
spec 3 1 46
= 232 13
mul0 1
law 236
refl 231
law 238
subst 235 230 0 237 239
subst 233 2 1 234 240
mulS 1 0
law 242
subst 229 231 1 241 243
gen 244
mp 28 228 245
intro 246
+ 18 89
+ 17 113
= 248 249
imp 21 250
all 251
+ 8 0
+ 5 120
= 253 254
ind 21
+ 18 0
= 257 1
= 18 77
= 1 85
refl 120
law 261
subst 260 120 1 150 262
refl 8
law 264
subst 259 1 120 263 265
add0 8
law 267
subst 258 8 254 266 268
mp 255 256 269
+ 156 17
+ 271 6
= 272 1
s 19
+ 271 5
s 275
= 276 1
s 20
+ 156 18
s 279
= 280 1
+ 17 9
+ 156 161
+ 156 1
= 283 284
= 1 157
refl 113
law 287
subst 286 113 9 217 288
refl 282
law 290
subst 285 9 113 289 291
= 1 283
addS 17 8
law 294
subst 293 282 278 295 291
subst 281 282 249 292 296
= 276 89
refl 274
law 299
subst 298 19 20 46 300
subst 277 278 249 297 301
addS 18 1
law 303
subst 273 274 249 302 304
intro 305
gen 306
mp 252 270 307
gen 308
gen 309
mp 24 247 310
intro 311
+ 89 5
= 113 313
imp 14 314
all 315
= 120 2
ind 14
= 85 1
+ 0 5
= 1 320
refl 2
law 322
subst 321 2 1 234 323
subst 319 1 2 324 150
mp 317 318 325
= 157 1
= 161 1
s 13
+ 6 17
= 1 330
spec 11 1 46
spec 10 5 332
refl 313
law 334
subst 331 313 329 333 335
= 161 89
refl 9
law 338
subst 337 8 13 46 339
subst 328 329 313 336 340
subst 327 9 313 341 217
intro 342
gen 343
mp 316 326 344
gen 345
mp 16 312 346
intro 347
+ 6 89
s 113
= 349 350
imp 10 351
all 352
+ 89 0
s 120
= 354 355
ind 10
+ 6 0
= 358 1
= 6 89
refl 89
law 361
subst 360 1 120 263 362
add0 89
law 364
subst 359 89 355 363 365
mp 356 357 366
+ 41 6
= 368 1
s 7
+ 41 5
s 371
= 372 1
s 9
s 161
= 375 89
refl 374
law 377
subst 376 9 113 289 378
= 372 89
refl 370
law 381
subst 380 7 9 46 382
subst 373 374 350 379 383
addS 6 1
law 385
subst 369 370 350 384 386
intro 387
gen 388
mp 353 367 389
gen 390
mp 12 348 391
intro 392
+ 0 89
= 394 89
imp 3 395
all 396
+ 0 0
= 398 0
ind 3
add0 0
law 401
mp 399 400 402
+ 0 6
= 404 1
s 2
s 320
= 407 89
refl 406
law 409
subst 408 2 1 46 410
addS 0 1
law 412
subst 405 406 89 411 413
intro 414
gen 415
mp 397 403 416
mp 4 393 417"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((n1 + n2) = (n1 * (Nat.succ n0))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((n1 + n2) = (n1 * (Nat.succ n0)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_enatc_selfmul_225bda567cee
