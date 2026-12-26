import Replay
import PellGeneratorMinLinked
import PellGeneratorZboundFormal
import PellZPowerXFormal
namespace Peanlib.PellGeneratorMinFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellGeneratorMinLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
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
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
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
= 10 3
+ 32 3
* 81 81
+ 82 32
+ 3 3
* 84 84
+ 85 3
+ 83 86
* 87 87
+ 88 83
s 89
+ 90 37
* 32 54
s 92
= 91 93
imp 94 40
all 95
imp 96 40
* 37 93
+ 98 89
= 51 99
imp 100 40
all 101
imp 102 40
imp 103 40
imp 97 104
imp 105 40
+ 6 9
* 107 107
+ 108 6
+ 10 50
* 110 110
+ 111 10
+ 109 112
* 113 113
+ 114 109
s 115
+ 116 37
s 1
* 118 54
s 119
= 117 120
imp 121 40
all 122
imp 123 40
* 37 120
+ 125 115
= 51 126
imp 127 40
all 128
imp 129 40
imp 130 40
imp 124 131
imp 132 40
s 50
+ 134 37
v n11
= 135 136
imp 137 40
all 138
imp 139 40
s 51
+ 141 37
* 134 10
s 143
= 142 144
imp 145 40
all 146
imp 147 40
* 37 144
+ 149 51
= 9 150
imp 151 40
all 152
imp 153 40
imp 154 40
imp 148 155
imp 156 40
s 54
+ 158 37
s 134
* 160 10
s 161
= 159 162
imp 163 40
all 164
imp 165 40
* 37 162
+ 167 54
= 9 168
imp 169 40
all 170
imp 171 40
imp 172 40
imp 166 173
imp 174 40
+ 5 6
* 176 176
+ 177 5
+ 9 10
* 179 179
+ 180 9
+ 178 181
* 182 182
+ 183 178
= 0 184
+ 50 51
* 186 186
+ 187 50
+ 54 37
* 189 189
+ 190 54
+ 188 191
* 192 192
+ 193 188
= 1 194
v n30
* 5 196
v n29
* 6 198
+ 197 199
v n32
v n28
* 9 202
v n27
* 10 204
+ 203 205
* 201 206
v n31
* 10 202
* 9 204
+ 209 210
* 208 211
+ 207 212
+ 200 213
+ 214 51
* 6 196
* 5 198
+ 216 217
* 208 206
* 201 211
+ 219 220
+ 218 221
+ 222 50
= 215 223
* 5 202
* 6 204
+ 225 226
* 9 196
* 10 198
+ 228 229
+ 227 230
+ 231 37
* 6 202
* 5 204
+ 233 234
* 10 196
* 9 198
+ 236 237
+ 235 238
+ 239 54
= 232 240
imp 241 40
imp 56 242
imp 243 40
imp 244 40
imp 224 245
imp 246 40
imp 247 40
imp 53 248
imp 249 40
imp 250 40
imp 195 251
imp 252 40
imp 253 40
imp 185 254
imp 255 40
imp 256 40
all 257
imp 258 40
imp 259 40
all 260
imp 261 40
imp 262 40
all 263
imp 264 40
imp 265 40
all 266
imp 267 40
imp 268 40
all 269
imp 270 40
imp 271 40
all 272
imp 273 40
imp 274 40
all 275
imp 276 40
imp 277 40
all 278
imp 279 40
imp 175 280
imp 157 281
imp 140 282
all 283
all 284
all 285
imp 286 40
imp 133 287
imp 288 40
imp 289 40
imp 106 290
imp 291 40
imp 292 40
all 293
imp 294 40
imp 295 40
all 296
imp 297 40
imp 80 298
= 9 3
+ 32 37
= 301 9
imp 302 40
all 303
imp 304 40
s 136
* 306 54
s 307
= 117 308
imp 309 40
all 310
imp 311 40
* 37 308
+ 313 115
= 51 314
imp 315 40
all 316
imp 317 40
imp 318 40
imp 312 319
imp 320 40
v n14
= 135 322
imp 323 40
all 324
imp 325 40
v n34
* 5 327
v n33
* 6 329
+ 328 330
v n36
* 9 201
* 10 208
+ 333 334
* 332 335
v n35
* 10 201
* 9 208
+ 338 339
* 337 340
+ 336 341
+ 331 342
+ 343 51
* 6 327
* 5 329
+ 345 346
* 337 335
* 332 340
+ 348 349
+ 347 350
+ 351 50
= 344 352
* 5 201
* 6 208
+ 354 355
* 9 327
* 10 329
+ 357 358
+ 356 359
+ 360 37
* 6 201
* 5 208
+ 362 363
* 10 327
* 9 329
+ 365 366
+ 364 367
+ 368 54
= 361 369
imp 370 40
imp 56 371
imp 372 40
imp 373 40
imp 353 374
imp 375 40
imp 376 40
imp 53 377
imp 378 40
imp 379 40
imp 195 380
imp 381 40
imp 382 40
imp 185 383
imp 384 40
imp 385 40
all 386
imp 387 40
imp 388 40
all 389
imp 390 40
imp 391 40
all 392
imp 393 40
imp 394 40
all 395
imp 396 40
imp 397 40
all 398
imp 399 40
imp 400 40
all 401
imp 402 40
imp 403 40
all 404
imp 405 40
imp 406 40
all 407
imp 408 40
imp 175 409
imp 157 410
imp 326 411
all 412
all 413
all 414
imp 415 40
imp 321 416
imp 417 40
imp 418 40
imp 106 419
imp 420 40
imp 421 40
all 422
imp 423 40
imp 424 40
all 425
imp 426 40
= 5 50
= 6 51
= 9 37
= 10 54
imp 431 40
imp 430 432
imp 433 40
imp 434 40
imp 429 435
imp 436 40
imp 437 40
imp 428 438
imp 439 40
imp 427 440
all 441
all 442
all 443
all 444
imp 305 445
imp 300 446
imp 447 40
imp 299 448
imp 449 40
= 0 50
= 1 51
= 5 54
= 6 37
imp 454 40
imp 453 455
imp 456 40
imp 457 40
imp 452 458
imp 459 40
imp 460 40
imp 451 461
imp 462 40
imp 463 40
= 0 51
= 1 50
= 5 37
= 6 54
imp 468 40
imp 467 469
imp 470 40
imp 471 40
imp 466 472
imp 473 40
imp 474 40
imp 465 475
imp 476 40
imp 464 477
imp 478 40
imp 450 479
imp 480 40
imp 481 40
imp 12 482
imp 483 40
imp 484 40
all 485
imp 486 40
imp 487 40
all 488
imp 489 40
imp 490 40
all 491
imp 492 40
imp 493 40
all 494
imp 495 40
imp 496 40
all 497
imp 498 40
imp 499 40
all 500
imp 501 40
imp 79 502
imp 56 503
imp 53 504
all 505
all 506
all 507
all 508
* 1 63
* 0 67
+ 510 511
+ 59 512
+ 513 3
* 0 63
* 1 67
+ 515 516
+ 73 517
+ 518 32
= 514 519
+ 32 50
s 521
+ 522 37
= 523 10
imp 524 40
all 525
imp 526 40
+ 1 5
+ 528 37
= 529 110
imp 530 40
all 531
imp 532 40
imp 527 533
imp 520 534
imp 56 535
imp 53 536
imp 509 537
imp 49 538
imp 43 539
imp 34 540
imp 12 541
imp 8 542
imp 4 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorMinLinked.target = (.imp Peanlib.PellGeneratorZboundFormal.fullTarget (.imp Peanlib.PellZPowerXFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellGeneratorZboundFormal.fullTarget (.imp Peanlib.PellZPowerXFormal.fullTarget fullTarget)) := terminalExact ▸ PellGeneratorMinLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorZboundFormal.fullTarget)
    Peanlib.PellGeneratorZboundFormal.fullPA.2.1 h0 Peanlib.PellGeneratorZboundFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellZPowerXFormal.fullTarget)
    Peanlib.PellZPowerXFormal.fullPA.2.1 h1 Peanlib.PellZPowerXFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorMinFormal
#print axioms Peanlib.PellGeneratorMinFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorMinFormal.fullDerivation
#print axioms Peanlib.PellGeneratorMinFormal.fullPA
#print axioms Peanlib.PellGeneratorMinFormal.exportedNegative
