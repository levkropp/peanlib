import IntMoreReplays

namespace Replay_magnitude_auto_51b03d92358da8c8
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
= 1 1
s 0
+ 3 0
+ 0 3
= 4 5
v n0
s 7
s 8
+ 9 0
s 3
+ 11 7
+ 0 12
= 10 13
+ 12 0
+ 0 9
= 15 16
bot
imp 17 18
imp 14 19
imp 20 18
imp 21 18
imp 6 22
imp 23 18
imp 24 18
imp 6 25
imp 26 18
imp 27 18
imp 2 28
imp 29 18
imp 30 18
imp 2 31
imp 32 18
all 33"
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
+ 0 0
= 25 25
s 0
+ 27 0
+ 0 27
= 28 29
s 1
s 31
+ 32 0
s 27
+ 34 1
+ 0 35
= 33 36
+ 35 0
+ 0 32
= 38 39
bot
imp 40 41
imp 37 42
imp 43 41
imp 44 41
imp 30 45
imp 46 41
imp 47 41
imp 30 48
imp 49 41
imp 50 41
imp 26 51
imp 52 41
hyp
refl 25
law 55
mp 26 54 56
= 28 1
= 1 29
spec 3 27 54
refl 29
law 61
subst 59 29 27 60 62
add0 27
law 64
subst 58 27 29 63 65
mp 30 54 66
s 6
+ 68 0
= 69 1
+ 27 1
+ 27 71
+ 34 5
+ 0 73
= 1 74
= 74 1
+ 0 72
spec 3 72 54
= 74 2
= 73 1
+ 27 27
+ 81 1
= 82 72
+ 27 5
+ 84 1
+ 27 8
= 85 86
all 87
spec 23 27 54
spec 88 27 89
spec 83 1 90
= 73 13
= 1 81
= 81 1
s 28
= 95 31
refl 95
law 97
subst 96 28 27 65 98
addS 27 0
law 100
subst 94 95 34 99 101
refl 81
law 103
subst 93 81 34 102 104
refl 35
law 106
subst 92 34 81 105 107
subst 80 82 72 91 108
refl 36
law 110
subst 79 35 72 109 111
subst 76 77 72 78 112
subst 75 36 72 113 111
+ 72 0
add0 72
law 116
+ 1 0
= 69 118
= 68 1
+ 71 27
+ 84 27
= 122 1
+ 1 27
+ 27 124
+ 5 27
+ 27 126
= 127 71
spec 15 1 54
spec 14 27 129
refl 125
law 131
subst 128 124 71 130 132
spec 88 1 89
spec 87 27 134
subst 123 125 72 133 135
s 71
= 1 122
+ 71 0
s 139
+ 84 0
s 141
= 142 31
add0 71
law 144
refl 140
law 146
subst 143 139 71 145 147
addS 71 0
law 149
subst 123 140 137 148 150
refl 121
law 152
subst 138 121 137 151 153
= 68 31
= 6 1
= 1 126
= 126 1
s 118
+ 5 0
s 160
= 161 31
add0 1
law 163
refl 159
law 165
subst 162 118 1 164 166
addS 1 0
law 168
subst 158 159 31 167 169
refl 124
law 171
subst 157 124 31 170 172
subst 156 124 71 130 173
refl 32
law 175
subst 155 31 71 174 176
subst 120 137 121 154 177
subst 120 121 72 136 178
refl 33
law 180
subst 119 32 72 179 181
subst 70 115 72 117 182
subst 70 72 36 114 183
mp 37 54 184
+ 73 0
= 186 1
+ 0 68
= 1 188
= 188 1
= 188 2
refl 39
law 192
subst 191 32 72 179 193
subst 190 77 72 78 194
subst 189 39 72 195 193
= 186 118
refl 38
law 198
subst 197 35 72 109 199
subst 187 115 72 117 200
subst 187 72 39 196 201
mp 40 185 202
intro 203
mp 44 67 204
intro 205
mp 47 67 206
intro 207
mp 50 57 208
intro 209
mp 53 57 210
intro 211
gen 212
intro 213
+ 18 31
+ 5 31
+ 17 216
= 215 217
imp 21 218
all 219
+ 8 0
+ 5 118
= 221 222
ind 21
+ 18 0
= 225 1
+ 17 1
= 18 227
= 1 160
refl 118
law 230
subst 229 118 1 164 231
refl 8
law 233
subst 228 1 118 232 234
add0 8
law 236
subst 226 8 222 235 237
mp 223 224 238
v n3
+ 240 17
+ 241 6
= 242 1
s 19
+ 241 5
s 245
= 246 1
s 20
+ 240 18
s 249
= 250 1
+ 17 9
s 18
+ 240 253
+ 240 1
= 254 255
+ 17 6
= 1 257
addS 5 1
law 259
refl 216
law 261
subst 258 216 9 260 262
refl 252
law 264
subst 256 9 216 263 265
= 1 254
addS 17 8
law 268
subst 267 252 248 269 265
subst 251 252 217 266 270
= 246 31
refl 244
law 273
subst 272 19 20 54 274
subst 247 248 217 271 275
addS 18 1
law 277
subst 243 244 217 276 278
intro 279
gen 280
mp 220 239 281
gen 282
gen 283
mp 24 214 284
intro 285
+ 31 5
= 216 287
imp 14 288
all 289
= 118 2
ind 14
= 160 1
+ 0 5
= 1 294
spec 3 1 54
refl 2
law 297
subst 295 2 1 296 298
subst 293 1 2 299 164
mp 291 292 300
= 257 1
= 253 1
s 13
+ 6 17
= 1 305
spec 11 1 54
spec 10 5 307
refl 287
law 309
subst 306 287 304 308 310
= 253 31
refl 9
law 313
subst 312 8 13 54 314
subst 303 304 287 311 315
subst 302 9 287 316 260
intro 317
gen 318
mp 290 301 319
gen 320
mp 16 286 321
intro 322
+ 6 31
s 216
= 324 325
imp 10 326
all 327
+ 31 0
= 329 159
ind 10
+ 6 0
= 332 1
= 6 31
refl 31
law 335
subst 334 1 118 232 336
add0 31
law 338
subst 333 31 159 337 339
mp 330 331 340
s 17
+ 342 6
= 343 1
s 7
+ 342 5
s 346
= 347 1
s 9
s 253
= 350 31
refl 349
law 352
subst 351 9 216 263 353
= 347 31
refl 345
law 356
subst 355 7 9 54 357
subst 348 349 325 354 358
addS 6 1
law 360
subst 344 345 325 359 361
intro 362
gen 363
mp 328 341 364
gen 365
mp 12 323 366
intro 367
+ 0 31
= 369 31
imp 3 370
all 371
= 25 0
ind 3
add0 0
law 375
mp 373 374 376
+ 0 6
= 378 1
s 2
s 294
= 381 31
refl 380
law 383
subst 382 2 1 54 384
addS 0 1
law 386
subst 379 380 31 385 387
intro 388
gen 389
mp 372 377 390
mp 4 368 391"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → (((((Nat.succ (Nat.succ 0)) + n0) + 0) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((Nat.succ (Nat.succ 0)) + n0) + 0) = (0 + (Nat.succ (Nat.succ n0)))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay_magnitude_auto_51b03d92358da8c8
