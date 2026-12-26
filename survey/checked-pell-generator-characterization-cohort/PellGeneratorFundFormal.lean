import Replay
import PellGeneratorFundLinked
import PellGeneratorMinFormal
namespace Peanlib.PellGeneratorFundFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (PellGeneratorFundLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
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
+ 36 10
= 37 1
bot
imp 38 39
all 40
imp 41 39
s 9
+ 43 10
= 44 6
imp 45 39
all 46
imp 47 39
v n8
* 49 18
v n9
* 51 21
+ 50 52
+ 15 53
+ 54 3
* 51 18
* 49 21
+ 56 57
+ 27 58
+ 59 32
= 55 60
= 1 3
+ 32 3
* 63 63
+ 64 32
+ 3 3
* 66 66
+ 67 3
+ 65 68
* 69 69
+ 70 65
s 71
+ 72 10
* 32 9
s 74
= 73 75
imp 76 39
all 77
imp 78 39
* 10 75
+ 80 71
= 6 81
imp 82 39
all 83
imp 84 39
imp 85 39
imp 79 86
imp 87 39
v n6
+ 89 0
* 90 90
+ 91 89
+ 1 5
* 93 93
+ 94 1
+ 92 95
* 96 96
+ 97 92
s 98
+ 99 10
s 49
* 101 9
s 102
= 100 103
imp 104 39
all 105
imp 106 39
* 10 103
+ 108 98
= 6 109
imp 110 39
all 111
imp 112 39
imp 113 39
imp 107 114
imp 115 39
s 5
+ 117 10
v n11
= 118 119
imp 120 39
all 121
imp 122 39
s 6
+ 124 10
* 117 1
s 126
= 125 127
imp 128 39
all 129
imp 130 39
* 10 127
+ 132 6
= 0 133
imp 134 39
all 135
imp 136 39
imp 137 39
imp 131 138
imp 139 39
s 117
* 141 1
s 142
= 44 143
imp 144 39
all 145
imp 146 39
* 10 143
+ 148 9
= 0 149
imp 150 39
all 151
imp 152 39
imp 153 39
imp 147 154
imp 155 39
v n7
+ 157 89
* 158 158
+ 159 157
+ 0 1
* 161 161
+ 162 0
+ 160 163
* 164 164
+ 165 160
= 51 166
+ 5 6
* 168 168
+ 169 5
+ 9 10
* 171 171
+ 172 9
+ 170 173
* 174 174
+ 175 170
= 49 176
v n26
* 157 178
v n25
* 89 180
+ 179 181
v n28
v n24
* 0 184
v n23
* 1 186
+ 185 187
* 183 188
v n27
* 1 184
* 0 186
+ 191 192
* 190 193
+ 189 194
+ 182 195
+ 196 6
* 89 178
* 157 180
+ 198 199
* 190 188
* 183 193
+ 201 202
+ 200 203
+ 204 5
= 197 205
* 157 184
* 89 186
+ 207 208
* 0 178
* 1 180
+ 210 211
+ 209 212
+ 213 10
* 89 184
* 157 186
+ 215 216
* 1 178
* 0 180
+ 218 219
+ 217 220
+ 221 9
= 214 222
imp 223 39
imp 12 224
imp 225 39
imp 226 39
imp 206 227
imp 228 39
imp 229 39
imp 8 230
imp 231 39
imp 232 39
imp 177 233
imp 234 39
imp 235 39
imp 167 236
imp 237 39
imp 238 39
all 239
imp 240 39
imp 241 39
all 242
imp 243 39
imp 244 39
all 245
imp 246 39
imp 247 39
all 248
imp 249 39
imp 250 39
all 251
imp 252 39
imp 253 39
all 254
imp 255 39
imp 256 39
all 257
imp 258 39
imp 259 39
all 260
imp 261 39
imp 156 262
imp 140 263
imp 123 264
all 265
all 266
all 267
imp 268 39
imp 116 269
imp 270 39
imp 271 39
imp 88 272
imp 273 39
imp 274 39
all 275
imp 276 39
imp 277 39
all 278
imp 279 39
imp 62 280
= 0 3
+ 32 10
= 283 0
imp 284 39
all 285
imp 286 39
s 119
* 288 9
s 289
= 100 290
imp 291 39
all 292
imp 293 39
* 10 290
+ 295 98
= 6 296
imp 297 39
all 298
imp 299 39
imp 300 39
imp 294 301
imp 302 39
v n14
= 118 304
imp 305 39
all 306
imp 307 39
v n30
* 157 309
v n29
* 89 311
+ 310 312
v n32
* 0 183
* 1 190
+ 315 316
* 314 317
v n31
* 1 183
* 0 190
+ 320 321
* 319 322
+ 318 323
+ 313 324
+ 325 6
* 89 309
* 157 311
+ 327 328
* 319 317
* 314 322
+ 330 331
+ 329 332
+ 333 5
= 326 334
* 157 183
* 89 190
+ 336 337
* 0 309
* 1 311
+ 339 340
+ 338 341
+ 342 10
* 89 183
* 157 190
+ 344 345
* 1 309
* 0 311
+ 347 348
+ 346 349
+ 350 9
= 343 351
imp 352 39
imp 12 353
imp 354 39
imp 355 39
imp 335 356
imp 357 39
imp 358 39
imp 8 359
imp 360 39
imp 361 39
imp 177 362
imp 363 39
imp 364 39
imp 167 365
imp 366 39
imp 367 39
all 368
imp 369 39
imp 370 39
all 371
imp 372 39
imp 373 39
all 374
imp 375 39
imp 376 39
all 377
imp 378 39
imp 379 39
all 380
imp 381 39
imp 382 39
all 383
imp 384 39
imp 385 39
all 386
imp 387 39
imp 388 39
all 389
imp 390 39
imp 156 391
imp 140 392
imp 308 393
all 394
all 395
all 396
imp 397 39
imp 303 398
imp 399 39
imp 400 39
imp 88 401
imp 402 39
imp 403 39
all 404
imp 405 39
imp 406 39
all 407
imp 408 39
= 157 5
= 89 6
= 0 10
= 1 9
imp 413 39
imp 412 414
imp 415 39
imp 416 39
imp 411 417
imp 418 39
imp 419 39
imp 410 420
imp 421 39
imp 409 422
all 423
all 424
all 425
all 426
imp 287 427
imp 282 428
imp 429 39
imp 281 430
imp 431 39
= 51 5
= 49 6
= 157 9
= 89 10
imp 436 39
imp 435 437
imp 438 39
imp 439 39
imp 434 440
imp 441 39
imp 442 39
imp 433 443
imp 444 39
imp 445 39
= 51 6
= 49 5
= 157 10
= 89 9
imp 450 39
imp 449 451
imp 452 39
imp 453 39
imp 448 454
imp 455 39
imp 456 39
imp 447 457
imp 458 39
imp 446 459
imp 460 39
imp 432 461
imp 462 39
imp 463 39
imp 4 464
imp 465 39
imp 466 39
all 467
imp 468 39
imp 469 39
all 470
imp 471 39
imp 472 39
all 473
imp 474 39
imp 475 39
all 476
imp 477 39
imp 478 39
all 479
imp 480 39
imp 481 39
all 482
imp 483 39
imp 61 484
imp 12 485
imp 8 486
all 487
all 488
all 489
all 490
imp 491 39
imp 48 492
imp 493 39
imp 494 39
imp 42 495
imp 496 39
+ 49 157
+ 498 10
= 499 93
imp 500 39
all 501
imp 502 39
imp 42 503
imp 61 504
imp 12 505
imp 8 506
all 507
all 508
all 509
all 510
imp 511 39
imp 48 512
imp 513 39
imp 514 39
imp 42 515
imp 516 39
imp 497 517
imp 34 518
imp 12 519
imp 8 520
imp 4 521
all 522
all 523
all 524
all 525
all 526
all 527"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorFundLinked.target = (.imp Peanlib.PellGeneratorMinFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellGeneratorMinFormal.fullTarget fullTarget) := terminalExact ▸ PellGeneratorFundLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorMinFormal.fullTarget)
    Peanlib.PellGeneratorMinFormal.fullPA.2.1 h0 Peanlib.PellGeneratorMinFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorFundFormal
#print axioms Peanlib.PellGeneratorFundFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorFundFormal.fullDerivation
#print axioms Peanlib.PellGeneratorFundFormal.fullPA
#print axioms Peanlib.PellGeneratorFundFormal.exportedNegative
