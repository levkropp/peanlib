import Replay
import PellFundMonotonicUniqueLinked
import PellPowerGraphFormal
namespace Peanlib.PellFundMonotonicUniqueFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellFundMonotonicUniqueLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
= 1 3
s 3
+ 6 3
* 7 7
+ 8 6
+ 3 3
* 10 10
+ 11 3
+ 9 12
* 13 13
+ 14 9
s 15
v n0
+ 16 17
v n1
* 6 19
s 20
= 18 21
bot
imp 22 23
all 24
imp 25 23
v n2
* 17 21
+ 28 15
= 27 29
imp 30 23
all 31
imp 32 23
imp 33 23
imp 26 34
imp 35 23
v n10
+ 37 0
* 38 38
+ 39 37
v n7
+ 1 41
* 42 42
+ 43 1
+ 40 44
* 45 45
+ 46 40
s 47
+ 48 17
v n12
s 50
* 51 19
s 52
= 49 53
imp 54 23
all 55
imp 56 23
* 17 53
+ 58 47
= 27 59
imp 60 23
all 61
imp 62 23
imp 63 23
imp 57 64
imp 65 23
v n3
s 67
+ 68 17
v n15
= 69 70
imp 71 23
all 72
imp 73 23
s 27
+ 75 17
v n4
* 68 77
s 78
= 76 79
imp 80 23
all 81
imp 82 23
v n5
* 17 79
+ 85 27
= 84 86
imp 87 23
all 88
imp 89 23
imp 90 23
imp 83 91
imp 92 23
s 19
+ 94 17
s 68
* 96 77
s 97
= 95 98
imp 99 23
all 100
imp 101 23
* 17 98
+ 103 19
= 84 104
imp 105 23
all 106
imp 107 23
imp 108 23
imp 102 109
imp 110 23
v n6
+ 41 112
* 113 113
+ 114 41
+ 84 77
* 116 116
+ 117 84
+ 115 118
* 119 119
+ 120 115
= 0 121
+ 67 27
* 123 123
+ 124 67
+ 19 17
* 126 126
+ 127 19
+ 125 128
* 129 129
+ 130 125
= 1 131
* 67 27
= 133 3
v n26
* 41 135
v n25
* 112 137
+ 136 138
v n28
v n24
* 84 141
v n23
* 77 143
+ 142 144
* 140 145
v n27
* 77 141
* 84 143
+ 148 149
* 147 150
+ 146 151
+ 139 152
+ 153 27
* 112 135
* 41 137
+ 155 156
* 147 145
* 140 150
+ 158 159
+ 157 160
+ 161 67
= 154 162
* 19 17
= 164 3
* 41 141
* 112 143
+ 166 167
* 84 135
* 77 137
+ 169 170
+ 168 171
+ 172 17
* 112 141
* 41 143
+ 174 175
* 77 135
* 84 137
+ 177 178
+ 176 179
+ 180 19
= 173 181
imp 182 23
imp 165 183
imp 184 23
imp 185 23
imp 163 186
imp 187 23
imp 188 23
imp 134 189
imp 190 23
imp 191 23
imp 132 192
imp 193 23
imp 194 23
imp 122 195
imp 196 23
imp 197 23
all 198
imp 199 23
imp 200 23
all 201
imp 202 23
imp 203 23
all 204
imp 205 23
imp 206 23
all 207
imp 208 23
imp 209 23
all 210
imp 211 23
imp 212 23
all 213
imp 214 23
imp 215 23
all 216
imp 217 23
imp 218 23
all 219
imp 220 23
imp 111 221
imp 93 222
imp 74 223
all 224
all 225
all 226
imp 227 23
imp 66 228
imp 229 23
imp 230 23
imp 36 231
imp 232 23
imp 233 23
all 234
imp 235 23
imp 236 23
all 237
imp 238 23
imp 5 239
= 0 3
+ 6 17
= 242 0
imp 243 23
all 244
imp 245 23
+ 112 84
* 247 247
+ 248 112
+ 77 67
* 250 250
+ 251 77
+ 249 252
* 253 253
+ 254 249
s 255
+ 256 17
s 70
* 258 19
s 259
= 257 260
imp 261 23
all 262
imp 263 23
* 17 260
+ 265 255
= 27 266
imp 267 23
all 268
imp 269 23
imp 270 23
imp 264 271
imp 272 23
v n18
= 69 274
imp 275 23
all 276
imp 277 23
v n30
* 41 279
v n29
* 112 281
+ 280 282
v n32
* 84 140
* 77 147
+ 285 286
* 284 287
v n31
* 77 140
* 84 147
+ 290 291
* 289 292
+ 288 293
+ 283 294
+ 295 27
* 112 279
* 41 281
+ 297 298
* 289 287
* 284 292
+ 300 301
+ 299 302
+ 303 67
= 296 304
* 41 140
* 112 147
+ 306 307
* 84 279
* 77 281
+ 309 310
+ 308 311
+ 312 17
* 112 140
* 41 147
+ 314 315
* 77 279
* 84 281
+ 317 318
+ 316 319
+ 320 19
= 313 321
imp 322 23
imp 165 323
imp 324 23
imp 325 23
imp 305 326
imp 327 23
imp 328 23
imp 134 329
imp 330 23
imp 331 23
imp 132 332
imp 333 23
imp 334 23
imp 122 335
imp 336 23
imp 337 23
all 338
imp 339 23
imp 340 23
all 341
imp 342 23
imp 343 23
all 344
imp 345 23
imp 346 23
all 347
imp 348 23
imp 349 23
all 350
imp 351 23
imp 352 23
all 353
imp 354 23
imp 355 23
all 356
imp 357 23
imp 358 23
all 359
imp 360 23
imp 111 361
imp 93 362
imp 278 363
all 364
all 365
all 366
imp 367 23
imp 273 368
imp 369 23
imp 370 23
imp 36 371
imp 372 23
imp 373 23
all 374
imp 375 23
imp 376 23
all 377
imp 378 23
v n11
= 380 67
= 37 27
= 0 17
= 1 19
imp 384 23
imp 383 385
imp 386 23
imp 387 23
imp 382 388
imp 389 23
imp 390 23
imp 381 391
imp 392 23
imp 379 393
all 394
all 395
all 396
all 397
imp 246 398
imp 241 399
imp 400 23
imp 240 401
imp 402 23
= 257 53
imp 404 23
all 405
imp 406 23
+ 58 255
= 27 408
imp 409 23
all 410
imp 411 23
imp 412 23
imp 407 413
imp 414 23
imp 415 228
imp 416 23
imp 417 23
imp 36 418
imp 419 23
imp 420 23
all 421
imp 422 23
imp 423 23
all 424
imp 425 23
imp 5 426
= 41 67
= 112 27
= 84 17
= 77 19
imp 431 23
imp 430 432
imp 433 23
imp 434 23
imp 429 435
imp 436 23
imp 437 23
imp 428 438
imp 439 23
imp 379 440
all 441
all 442
all 443
all 444
imp 246 445
imp 241 446
imp 447 23
imp 427 448
imp 449 23
= 84 19
= 77 17
imp 452 23
imp 451 453
imp 454 23
imp 455 23
imp 429 456
imp 457 23
imp 458 23
imp 428 459
imp 460 23
imp 450 461
imp 403 462
imp 4 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
all 479"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundMonotonicUniqueLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget) := terminalExact ▸ PellFundMonotonicUniqueLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicUniqueFormal
#print axioms Peanlib.PellFundMonotonicUniqueFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicUniqueFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicUniqueFormal.fullPA
#print axioms Peanlib.PellFundMonotonicUniqueFormal.exportedNegative
