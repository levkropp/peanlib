import Replay
import PellZPowerTerminalLinked
import PellZPowerXFormal
import PellZPowerYPFormal
import PellZPowerYNFormal
import PellZPowerY0Formal
namespace Peanlib.PellZPowerFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (PellZPowerTerminalLinked.target))))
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
v n5
v n4
* 35 36
= 37 3
= 36 3
+ 32 3
* 40 40
+ 41 32
+ 3 3
* 43 43
+ 44 3
+ 42 45
* 46 46
+ 47 42
s 48
v n0
+ 49 50
v n1
* 32 52
s 53
= 51 54
bot
imp 55 56
all 57
imp 58 56
v n2
* 50 54
+ 61 48
= 60 62
imp 63 56
all 64
imp 65 56
imp 66 56
imp 59 67
imp 68 56
+ 10 35
* 70 70
+ 71 10
v n3
+ 36 73
* 74 74
+ 75 36
+ 72 76
* 77 77
+ 78 72
s 79
+ 80 50
s 6
* 82 52
s 83
= 81 84
imp 85 56
all 86
imp 87 56
* 50 84
+ 89 79
= 60 90
imp 91 56
all 92
imp 93 56
imp 94 56
imp 88 95
imp 96 56
s 73
+ 98 50
= 99 0
imp 100 56
all 101
imp 102 56
s 60
+ 104 50
* 98 36
s 106
= 105 107
imp 108 56
all 109
imp 110 56
* 50 107
+ 112 60
= 35 113
imp 114 56
all 115
imp 116 56
imp 117 56
imp 111 118
imp 119 56
s 52
+ 121 50
s 98
* 123 36
s 124
= 122 125
imp 126 56
all 127
imp 128 56
* 50 125
+ 130 52
= 35 131
imp 132 56
all 133
imp 134 56
imp 135 56
imp 129 136
imp 137 56
+ 9 10
* 139 139
+ 140 9
+ 35 36
* 142 142
+ 143 35
+ 141 144
* 145 145
+ 146 141
= 5 147
+ 73 60
* 149 149
+ 150 73
+ 52 50
* 152 152
+ 153 52
+ 151 154
* 155 155
+ 156 151
= 6 157
* 73 60
= 159 3
v n22
* 9 161
v n21
* 10 163
+ 162 164
v n24
v n20
* 35 167
v n19
* 36 169
+ 168 170
* 166 171
v n23
* 36 167
* 35 169
+ 174 175
* 173 176
+ 172 177
+ 165 178
+ 179 60
* 10 161
* 9 163
+ 181 182
* 173 171
* 166 176
+ 184 185
+ 183 186
+ 187 73
= 180 188
* 52 50
= 190 3
* 9 167
* 10 169
+ 192 193
* 35 161
* 36 163
+ 195 196
+ 194 197
+ 198 50
* 10 167
* 9 169
+ 200 201
* 36 161
* 35 163
+ 203 204
+ 202 205
+ 206 52
= 199 207
imp 208 56
imp 191 209
imp 210 56
imp 211 56
imp 189 212
imp 213 56
imp 214 56
imp 160 215
imp 216 56
imp 217 56
imp 158 218
imp 219 56
imp 220 56
imp 148 221
imp 222 56
imp 223 56
all 224
imp 225 56
imp 226 56
all 227
imp 228 56
imp 229 56
all 230
imp 231 56
imp 232 56
all 233
imp 234 56
imp 235 56
all 236
imp 237 56
imp 238 56
all 239
imp 240 56
imp 241 56
all 242
imp 243 56
imp 244 56
all 245
imp 246 56
imp 138 247
imp 120 248
imp 103 249
all 250
all 251
all 252
imp 253 56
imp 97 254
imp 255 56
imp 256 56
imp 69 257
imp 258 56
imp 259 56
all 260
imp 261 56
imp 262 56
all 263
imp 264 56
imp 39 265
= 35 3
+ 32 50
= 268 35
imp 269 56
all 270
imp 271 56
s 0
* 273 52
s 274
= 81 275
imp 276 56
all 277
imp 278 56
* 50 275
+ 280 79
= 60 281
imp 282 56
all 283
imp 284 56
imp 285 56
imp 279 286
imp 287 56
v n14
= 99 289
imp 290 56
all 291
imp 292 56
v n26
* 9 294
v n25
* 10 296
+ 295 297
v n28
* 35 166
* 36 173
+ 300 301
* 299 302
v n27
* 36 166
* 35 173
+ 305 306
* 304 307
+ 303 308
+ 298 309
+ 310 60
* 10 294
* 9 296
+ 312 313
* 304 302
* 299 307
+ 315 316
+ 314 317
+ 318 73
= 311 319
* 9 166
* 10 173
+ 321 322
* 35 294
* 36 296
+ 324 325
+ 323 326
+ 327 50
* 10 166
* 9 173
+ 329 330
* 36 294
* 35 296
+ 332 333
+ 331 334
+ 335 52
= 328 336
imp 337 56
imp 191 338
imp 339 56
imp 340 56
imp 320 341
imp 342 56
imp 343 56
imp 160 344
imp 345 56
imp 346 56
imp 158 347
imp 348 56
imp 349 56
imp 148 350
imp 351 56
imp 352 56
all 353
imp 354 56
imp 355 56
all 356
imp 357 56
imp 358 56
all 359
imp 360 56
imp 361 56
all 362
imp 363 56
imp 364 56
all 365
imp 366 56
imp 367 56
all 368
imp 369 56
imp 370 56
all 371
imp 372 56
imp 373 56
all 374
imp 375 56
imp 138 376
imp 120 377
imp 293 378
all 379
all 380
all 381
imp 382 56
imp 288 383
imp 384 56
imp 385 56
imp 69 386
imp 387 56
imp 388 56
all 389
imp 390 56
imp 391 56
all 392
imp 393 56
= 9 73
= 10 60
= 35 50
= 36 52
imp 398 56
imp 397 399
imp 400 56
imp 401 56
imp 396 402
imp 403 56
imp 404 56
imp 395 405
imp 406 56
imp 394 407
all 408
all 409
all 410
all 411
imp 272 412
imp 267 413
imp 414 56
imp 266 415
imp 416 56
s 5
+ 418 50
= 419 1
imp 420 56
all 421
imp 422 56
= 99 36
imp 424 56
all 425
imp 426 56
imp 423 427
imp 417 428
imp 38 429
imp 34 430
imp 12 431
imp 8 432
imp 4 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
s 9
+ 447 50
= 448 6
imp 449 56
all 450
imp 451 56
s 35
+ 453 50
= 454 10
imp 455 56
all 456
imp 457 56
= 122 60
imp 459 56
all 460
imp 461 56
imp 458 462
imp 452 463
imp 423 464
imp 417 465
imp 38 466
imp 34 467
imp 12 468
imp 8 469
imp 4 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
all 479
all 480
all 481
all 482
s 10
+ 484 50
= 485 35
imp 486 56
all 487
imp 488 56
= 105 52
imp 490 56
all 491
imp 492 56
imp 489 493
imp 452 494
imp 423 495
imp 417 496
imp 38 497
imp 34 498
imp 12 499
imp 8 500
imp 4 501
all 502
all 503
all 504
all 505
all 506
all 507
all 508
all 509
all 510
all 511
all 512
all 513
+ 35 3
+ 36 3
= 515 516
+ 52 3
+ 50 3
= 518 519
imp 517 520
imp 452 521
imp 423 522
imp 417 523
imp 38 524
imp 34 525
imp 12 526
imp 8 527
imp 4 528
all 529
all 530
all 531
all 532
all 533
all 534
all 535
all 536
all 537
all 538
all 539
all 540
imp 541 56
imp 514 542
imp 543 56
imp 544 56
imp 483 545
imp 546 56
imp 547 56
imp 446 548
imp 549 56"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellZPowerTerminalLinked.target = (.imp Peanlib.PellZPowerXFormal.fullTarget (.imp Peanlib.PellZPowerYPFormal.fullTarget (.imp Peanlib.PellZPowerYNFormal.fullTarget (.imp Peanlib.PellZPowerY0Formal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellZPowerXFormal.fullTarget (.imp Peanlib.PellZPowerYPFormal.fullTarget (.imp Peanlib.PellZPowerYNFormal.fullTarget (.imp Peanlib.PellZPowerY0Formal.fullTarget fullTarget)))) := terminalExact ▸ PellZPowerTerminalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellZPowerXFormal.fullTarget)
    Peanlib.PellZPowerXFormal.fullPA.2.1 h0 Peanlib.PellZPowerXFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellZPowerYPFormal.fullTarget)
    Peanlib.PellZPowerYPFormal.fullPA.2.1 h1 Peanlib.PellZPowerYPFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellZPowerYNFormal.fullTarget)
    Peanlib.PellZPowerYNFormal.fullPA.2.1 h2 Peanlib.PellZPowerYNFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellZPowerY0Formal.fullTarget)
    Peanlib.PellZPowerY0Formal.fullPA.2.1 h3 Peanlib.PellZPowerY0Formal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellZPowerFormal
#print axioms Peanlib.PellZPowerFormal.fullTargetExact
#print axioms Peanlib.PellZPowerFormal.fullDerivation
#print axioms Peanlib.PellZPowerFormal.fullPA
#print axioms Peanlib.PellZPowerFormal.exportedNegative
