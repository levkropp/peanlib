import Replay

namespace PellApproxLinjLinked
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n4
* 17 0
v n2
+ 18 19
* 17 10
+ 21 2
= 20 22
= 0 10
= 19 2
imp 25 6
imp 24 26
imp 27 6
imp 23 28
imp 16 29
imp 9 30
all 31
all 32
all 33
all 34
all 35
v n8
s 37
+ 38 2
z
s 40
s 41
s 42
s 43
v n9
* 44 45
+ 46 42
= 39 47
imp 48 6
all 49
imp 50 6
v n7
s 52
+ 53 2
= 54 47
imp 55 6
all 56
imp 57 6
v n6
s 59
+ 60 2
= 61 47
imp 62 6
all 63
imp 64 6
s 4
+ 66 2
= 67 47
imp 68 6
all 69
imp 70 6
s 17
+ 72 2
= 73 47
imp 74 6
all 75
imp 76 6
= 3 47
imp 78 6
all 79
imp 80 6
s 19
+ 82 2
= 83 47
imp 84 6
all 85
imp 86 6
= 12 47
imp 88 6
all 89
imp 90 6
* 44 37
+ 92 42
* 93 52
+ 94 59
* 93 95
+ 96 4
* 93 97
+ 98 17
* 93 0
+ 100 19
* 93 101
+ 102 10
* 93 103
+ 104 2
= 99 105
= 52 0
= 59 19
= 4 10
= 17 2
imp 110 6
imp 109 111
imp 112 6
imp 113 6
imp 108 114
imp 115 6
imp 116 6
imp 107 117
imp 118 6
imp 106 119
imp 91 120
imp 87 121
imp 81 122
imp 77 123
imp 71 124
imp 65 125
imp 58 126
imp 51 127
all 128
all 129
all 130
all 131
all 132
all 133
all 134
all 135
all 136
imp 36 137"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n4
* 17 0
v n2
+ 18 19
* 17 10
+ 21 2
= 20 22
= 0 10
= 19 2
imp 25 6
imp 24 26
imp 27 6
imp 23 28
imp 16 29
imp 9 30
all 31
all 32
all 33
all 34
all 35
imp 36 36
z
s 38
s 39
s 40
s 41
v n8
* 42 43
+ 44 40
v n7
* 45 46
v n6
+ 47 48
* 45 49
+ 50 4
* 45 0
+ 52 19
* 45 53
+ 54 10
= 51 55
= 17 2
imp 57 6
imp 56 58
imp 59 6
= 49 53
= 4 10
imp 62 6
imp 61 63
imp 64 6
= 46 0
= 48 19
imp 67 6
imp 66 68
imp 69 6
imp 62 58
imp 71 6
imp 72 6
imp 67 73
imp 74 6
hyp
mp 66 76 76
mp 67 76 76
mp 62 76 76
mp 57 79 76
intro 80
mp 72 78 81
intro 82
mp 75 77 83
intro 84
intro 85
intro 78
intro 87
mp 69 76 88
intro 89
dne 90
mp 67 86 91
intro 92
intro 77
intro 94
mp 69 76 95
intro 96
dne 97
mp 66 93 98
intro 99
v n9
* 42 101
+ 102 40
= 3 103
imp 104 6
all 105
imp 106 6
s 46
+ 108 2
= 109 103
imp 110 6
all 111
imp 112 6
s 43
+ 114 2
v n10
* 42 116
+ 117 40
= 115 118
imp 119 6
all 120
imp 121 6
= 12 118
imp 123 6
all 124
imp 125 6
* 103 43
+ 127 46
* 103 17
+ 129 2
= 128 130
= 43 17
= 46 2
imp 133 6
imp 132 134
imp 135 6
imp 131 136
imp 126 137
imp 122 138
s 101
+ 140 2
v n11
* 42 142
+ 143 40
= 141 144
imp 145 6
all 146
imp 147 6
= 12 144
imp 149 6
all 150
imp 151 6
* 118 101
+ 153 43
* 118 10
+ 155 2
= 154 156
= 101 10
= 43 2
imp 159 6
imp 158 160
imp 161 6
imp 157 162
imp 152 163
imp 148 164
all 165
v n12
* 42 167
+ 168 40
= 3 169
imp 170 6
all 171
imp 172 6
= 12 169
imp 174 6
all 175
imp 176 6
* 144 116
+ 178 19
* 144 10
+ 180 2
= 179 181
= 116 10
imp 183 26
imp 184 6
imp 182 185
imp 177 186
imp 173 187
all 188
all 189
v n13
* 42 191
+ 192 40
= 3 193
imp 194 6
all 195
imp 196 6
= 12 193
imp 198 6
all 199
imp 200 6
* 169 0
+ 202 19
* 169 10
+ 204 2
= 203 205
imp 206 28
imp 201 207
imp 197 208
all 209
all 210
all 211
mp 36 76 76
spec 35 45 213
spec 212 46 214
spec 190 48 215
spec 166 0 216
spec 139 19 217
mp 113 218 76
mp 107 219 76
mp 61 220 76
mp 70 100 221
intro 222
intro 79
intro 224
mp 64 76 225
intro 226
dne 227
mp 62 223 228
intro 229
mp 61 76 76
intro 231
intro 232
mp 64 76 233
intro 234
dne 235
mp 61 230 236
intro 237
s 19
+ 239 2
= 240 103
imp 241 6
all 242
imp 243 6
s 48
+ 245 2
= 246 103
imp 247 6
all 248
imp 249 6
= 109 118
imp 251 6
all 252
imp 253 6
* 103 128
+ 255 48
+ 129 0
* 103 257
+ 258 2
= 256 259
= 128 257
= 48 2
imp 262 6
imp 261 263
imp 264 6
imp 260 265
imp 126 266
imp 254 267
= 115 144
imp 269 6
all 270
imp 271 6
* 118 154
+ 273 46
= 274 156
= 154 10
imp 276 134
imp 277 6
imp 275 278
imp 152 279
imp 272 280
all 281
+ 178 101
* 144 283
+ 284 19
= 285 181
= 283 10
imp 287 26
imp 288 6
imp 286 289
imp 177 290
imp 173 291
all 292
all 293
spec 212 49 214
spec 294 4 295
spec 282 53 296
spec 268 10 297
mp 250 298 76
mp 244 299 76
mp 56 300 76
mp 65 238 301
intro 302
mp 57 76 76
intro 304
intro 305
mp 59 76 306
intro 307
dne 308
mp 57 303 309
intro 310
mp 56 76 76
intro 312
intro 313
mp 59 76 314
intro 315
dne 316
mp 56 311 317
intro 318
* 45 51
+ 320 17
* 45 55
+ 322 2
= 321 323
= 12 103
imp 325 6
all 326
imp 327 6
s 4
+ 329 2
= 330 103
imp 331 6
all 332
imp 333 6
= 246 118
imp 335 6
all 336
imp 337 6
* 103 256
+ 339 4
+ 258 19
* 103 341
+ 342 2
= 340 343
= 256 341
= 4 2
imp 346 6
imp 345 347
imp 348 6
imp 344 349
imp 126 350
imp 338 351
= 109 144
imp 353 6
all 354
imp 355 6
* 118 274
+ 357 48
= 358 156
= 274 10
imp 360 263
imp 361 6
imp 359 362
imp 152 363
imp 356 364
all 365
+ 284 43
* 144 367
+ 368 19
= 369 181
= 367 10
imp 371 26
imp 372 6
imp 370 373
imp 177 374
imp 173 375
all 376
all 377
spec 212 51 214
spec 378 17 379
spec 366 55 380
spec 352 2 381
mp 334 382 76
mp 328 383 76
mp 324 384 76
mp 60 319 385
intro 386
intro 387
intro 388
intro 389
intro 390
intro 391
intro 392
intro 393
intro 394
gen 395
gen 396
gen 397
gen 398
gen 399
gen 400
gen 401
gen 402
gen 403
intro 404
intro 405
intro 76
mp 37 406 407"
run_cmd PeanisMeta.Checked.install ``target ``certificate `PellApproxLinjLinked.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n1) + n2) = ((n0 * n3) + n4)) → (((n1 = n3) → ((n2 = n4) → False)) → False))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n5) + n6)) + n7)) + n8)) → (((n1 = n5) → ((((n2 = n6) → ((((n3 = n7) → ((n4 = n8) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → ((((n0 * n1) + n2) = ((n0 * n3) + n4)) → ((n1 = n3) ∧ (n2 = n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n1) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n1) + n2)) + n3)) + n4) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n5) + n6)) + n7)) + n8)) → ((n1 = n5) ∧ ((n2 = n6) ∧ ((n3 = n7) ∧ (n4 = n8))))))))))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PellApproxLinjLinked
