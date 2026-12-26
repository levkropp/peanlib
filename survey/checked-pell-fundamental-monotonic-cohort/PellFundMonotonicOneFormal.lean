import Replay
import PellFundMonotonicOneLinked
import PellPowerGraphFormal
import PellZPowerYPFormal
import PellZPowerYNFormal
namespace Peanlib.PellFundMonotonicOneFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (PellFundMonotonicOneLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n14
* 54 54
* 37 37
+ 61 62
* 60 63
v n15
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
v n4
= 82 83
imp 84 40
all 85
imp 86 40
v n13
+ 60 88
+ 89 37
+ 83 50
= 90 91
imp 92 40
all 93
imp 94 40
imp 87 95
imp 79 96
imp 56 97
imp 53 98
all 99
all 100
all 101
all 102
imp 103 40
imp 49 104
imp 105 40
imp 106 40
imp 43 107
imp 108 40
v n5
* 110 83
= 111 3
= 83 3
+ 32 3
* 114 114
+ 115 32
+ 3 3
* 117 117
+ 118 3
+ 116 119
* 120 120
+ 121 116
s 122
+ 123 37
* 32 54
s 125
= 124 126
imp 127 40
all 128
imp 129 40
* 37 126
+ 131 122
= 51 132
imp 133 40
all 134
imp 135 40
imp 136 40
imp 130 137
imp 138 40
+ 10 110
* 140 140
+ 141 10
* 91 91
+ 143 83
+ 142 144
* 145 145
+ 146 142
s 147
+ 148 37
s 6
* 150 54
s 151
= 149 152
imp 153 40
all 154
imp 155 40
* 37 152
+ 157 147
= 51 158
imp 159 40
all 160
imp 161 40
imp 162 40
imp 156 163
imp 164 40
s 50
+ 166 37
= 167 0
imp 168 40
all 169
imp 170 40
s 51
+ 172 37
* 166 83
s 174
= 173 175
imp 176 40
all 177
imp 178 40
* 37 175
+ 180 51
= 110 181
imp 182 40
all 183
imp 184 40
imp 185 40
imp 179 186
imp 187 40
s 54
+ 189 37
s 166
* 191 83
s 192
= 190 193
imp 194 40
all 195
imp 196 40
* 37 193
+ 198 54
= 110 199
imp 200 40
all 201
imp 202 40
imp 203 40
imp 197 204
imp 205 40
+ 9 10
* 207 207
+ 208 9
+ 110 83
* 210 210
+ 211 110
+ 209 212
* 213 213
+ 214 209
= 5 215
+ 50 51
* 217 217
+ 218 50
+ 54 37
* 220 220
+ 221 54
+ 219 222
* 223 223
+ 224 219
= 6 225
v n22
* 9 227
v n21
* 10 229
+ 228 230
v n24
v n20
* 110 233
v n19
* 83 235
+ 234 236
* 232 237
v n23
* 83 233
* 110 235
+ 240 241
* 239 242
+ 238 243
+ 231 244
+ 245 51
* 10 227
* 9 229
+ 247 248
* 239 237
* 232 242
+ 250 251
+ 249 252
+ 253 50
= 246 254
* 9 233
* 10 235
+ 256 257
* 110 227
* 83 229
+ 259 260
+ 258 261
+ 262 37
* 10 233
* 9 235
+ 264 265
* 83 227
* 110 229
+ 267 268
+ 266 269
+ 270 54
= 263 271
imp 272 40
imp 56 273
imp 274 40
imp 275 40
imp 255 276
imp 277 40
imp 278 40
imp 53 279
imp 280 40
imp 281 40
imp 226 282
imp 283 40
imp 284 40
imp 216 285
imp 286 40
imp 287 40
all 288
imp 289 40
imp 290 40
all 291
imp 292 40
imp 293 40
all 294
imp 295 40
imp 296 40
all 297
imp 298 40
imp 299 40
all 300
imp 301 40
imp 302 40
all 303
imp 304 40
imp 305 40
all 306
imp 307 40
imp 308 40
all 309
imp 310 40
imp 206 311
imp 188 312
imp 171 313
all 314
all 315
all 316
imp 317 40
imp 165 318
imp 319 40
imp 320 40
imp 139 321
imp 322 40
imp 323 40
all 324
imp 325 40
imp 326 40
all 327
imp 328 40
imp 113 329
= 110 3
+ 32 37
= 332 110
imp 333 40
all 334
imp 335 40
s 0
* 337 54
s 338
= 149 339
imp 340 40
all 341
imp 342 40
* 37 339
+ 344 147
= 51 345
imp 346 40
all 347
imp 348 40
imp 349 40
imp 343 350
imp 351 40
= 167 60
imp 353 40
all 354
imp 355 40
v n26
* 9 357
v n25
* 10 359
+ 358 360
v n28
* 110 232
* 83 239
+ 363 364
* 362 365
v n27
* 83 232
* 110 239
+ 368 369
* 367 370
+ 366 371
+ 361 372
+ 373 51
* 10 357
* 9 359
+ 375 376
* 367 365
* 362 370
+ 378 379
+ 377 380
+ 381 50
= 374 382
* 9 232
* 10 239
+ 384 385
* 110 357
* 83 359
+ 387 388
+ 386 389
+ 390 37
* 10 232
* 9 239
+ 392 393
* 83 357
* 110 359
+ 395 396
+ 394 397
+ 398 54
= 391 399
imp 400 40
imp 56 401
imp 402 40
imp 403 40
imp 383 404
imp 405 40
imp 406 40
imp 53 407
imp 408 40
imp 409 40
imp 226 410
imp 411 40
imp 412 40
imp 216 413
imp 414 40
imp 415 40
all 416
imp 417 40
imp 418 40
all 419
imp 420 40
imp 421 40
all 422
imp 423 40
imp 424 40
all 425
imp 426 40
imp 427 40
all 428
imp 429 40
imp 430 40
all 431
imp 432 40
imp 433 40
all 434
imp 435 40
imp 436 40
all 437
imp 438 40
imp 206 439
imp 188 440
imp 356 441
all 442
all 443
all 444
imp 445 40
imp 352 446
imp 447 40
imp 448 40
imp 139 449
imp 450 40
imp 451 40
all 452
imp 453 40
imp 454 40
all 455
imp 456 40
= 9 50
= 10 51
= 110 37
= 83 54
imp 461 40
imp 460 462
imp 463 40
imp 464 40
imp 459 465
imp 466 40
imp 467 40
imp 458 468
imp 469 40
imp 457 470
all 471
all 472
all 473
all 474
imp 336 475
imp 331 476
imp 477 40
imp 330 478
imp 479 40
= 50 32
= 51 3
= 54 3
= 37 3
imp 484 40
imp 483 485
imp 486 40
imp 487 40
imp 482 488
imp 489 40
imp 490 40
imp 481 491
imp 492 40
+ 110 3
+ 83 3
= 494 495
imp 493 496
imp 496 493
imp 498 40
imp 497 499
imp 500 40
imp 480 501
imp 112 502
imp 109 503
imp 34 504
imp 12 505
imp 8 506
imp 4 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
all 517
all 518
all 519"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundMonotonicOneLinked.target = (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellZPowerYPFormal.fullTarget (.imp Peanlib.PellZPowerYNFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellPowerGraphFormal.fullTarget (.imp Peanlib.PellZPowerYPFormal.fullTarget (.imp Peanlib.PellZPowerYNFormal.fullTarget fullTarget))) := terminalExact ▸ PellFundMonotonicOneLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h0 Peanlib.PellPowerGraphFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellZPowerYPFormal.fullTarget)
    Peanlib.PellZPowerYPFormal.fullPA.2.1 h1 Peanlib.PellZPowerYPFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellZPowerYNFormal.fullTarget)
    Peanlib.PellZPowerYNFormal.fullPA.2.1 h2 Peanlib.PellZPowerYNFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundMonotonicOneFormal
#print axioms Peanlib.PellFundMonotonicOneFormal.fullTargetExact
#print axioms Peanlib.PellFundMonotonicOneFormal.fullDerivation
#print axioms Peanlib.PellFundMonotonicOneFormal.fullPA
#print axioms Peanlib.PellFundMonotonicOneFormal.exportedNegative
