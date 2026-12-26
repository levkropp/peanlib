import Replay
import QRFormalLinks
import JacobiPrimeListLinked
import JacobiFullLinked
open Peanis
namespace Peanlib.JacobiLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def primeListTarget : Form := Peanlib.QRLinks.discharge 2 JacobiPrimeListLinked.target
theorem primeListDerivation : Derives .pa [] primeListTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) JacobiPrimeListLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation)
    Peanlib.QRLinks.fullDerivation
def fullTarget : Form := Peanlib.QRLinks.discharge 2 JacobiFullLinked.target
def expectedFullTarget : Form := peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n4
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n5
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
z
s 30
s 31
+ 32 2
= 33 10
imp 34 6
all 35
imp 36 6
* 10 2
= 38 0
imp 39 6
all 40
imp 41 6
= 2 31
imp 43 6
= 2 10
imp 44 45
imp 42 46
all 47
imp 48 6
imp 37 49
imp 50 6
= 2 32
imp 52 6
imp 53 6
imp 51 54
imp 55 6
imp 29 56
imp 9 57
all 58
all 59
* 31 10
s 61
= 33 62
imp 63 6
all 64
imp 65 6
* 2 62
+ 67 31
= 0 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 66 73
imp 74 6
v n8
s 76
+ 77 2
s 4
* 79 10
s 80
= 78 81
imp 82 6
all 83
imp 84 6
* 2 81
+ 86 76
= 0 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
= 12 13
imp 95 6
all 96
imp 97 6
* 79 13
s 99
= 3 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 0
= 20 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
v n7
* 79 114
s 115
= 12 116
imp 117 6
all 118
imp 119 6
* 2 116
+ 121 10
= 76 122
imp 123 6
all 124
imp 125 6
imp 126 6
imp 120 127
imp 128 6
* 0 10
s 130
+ 131 2
s 79
* 133 13
s 134
= 132 135
imp 136 6
all 137
imp 138 6
* 2 135
+ 140 130
= 20 141
imp 142 6
all 143
imp 144 6
imp 145 6
imp 139 146
imp 147 6
imp 148 6
imp 129 149
imp 150 6
imp 151 6
imp 113 152
imp 153 6
imp 154 6
all 155
imp 156 6
imp 157 6
all 158
imp 159 6
imp 98 160
all 161
imp 162 6
imp 94 163
imp 164 6
imp 165 6
imp 75 166
imp 167 6
imp 168 6
all 169
imp 170 6
imp 171 6
all 172
imp 173 6
= 3 114
imp 175 6
all 176
imp 177 6
v n11
* 1 179
s 180
= 12 181
imp 182 6
all 183
imp 184 6
v n12
* 2 181
+ 187 10
= 186 188
imp 189 6
all 190
imp 191 6
imp 192 6
imp 185 193
imp 194 6
imp 195 56
imp 178 196
all 197
all 198
v n6
s 200
+ 201 2
s 114
* 203 10
s 204
= 202 205
imp 206 6
all 207
imp 208 6
* 2 205
+ 210 200
= 0 211
imp 212 6
all 213
imp 214 6
imp 215 6
imp 209 216
imp 217 6
= 12 76
imp 219 6
all 220
imp 221 6
v n14
* 79 223
s 224
= 12 225
imp 226 6
all 227
imp 228 6
v n15
* 2 225
+ 231 10
= 230 232
imp 233 6
all 234
imp 235 6
imp 236 6
imp 229 237
imp 238 6
imp 239 149
imp 240 6
imp 241 6
imp 113 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 222 250
all 251
imp 252 6
imp 218 253
imp 254 6
imp 255 6
imp 75 256
imp 257 6
imp 258 6
all 259
imp 260 6
imp 261 6
all 262
imp 263 6
s 20
+ 265 2
* 77 10
s 267
= 266 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 20
= 0 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
v n9
= 12 282
imp 283 6
all 284
imp 285 6
s 13
v n13
* 287 288
s 289
= 12 290
imp 291 6
all 292
imp 293 6
* 2 290
+ 295 10
= 223 296
imp 297 6
all 298
imp 299 6
imp 300 6
imp 294 301
imp 302 6
v n10
= 38 304
imp 305 6
all 306
imp 307 6
= 10 30
imp 308 309
imp 308 6
* 0 0
* 4 10
+ 312 313
* 4 2
+ 186 315
= 314 316
imp 317 6
all 318
imp 319 6
imp 320 6
all 321
imp 322 6
imp 323 6
all 324
imp 325 6
= 10 31
imp 326 327
imp 326 6
= 10 32
imp 329 330
imp 331 6
imp 328 332
imp 333 6
imp 311 334
imp 335 6
imp 310 336
imp 337 6
imp 338 6
imp 303 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 149
imp 345 6
imp 346 6
imp 113 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 6
all 353
imp 354 6
imp 286 355
all 356
imp 357 6
imp 281 358
imp 359 6
imp 360 6
imp 75 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
+ 287 2
= 370 205
imp 371 6
all 372
imp 373 6
+ 210 13
= 0 375
imp 376 6
all 377
imp 378 6
imp 379 6
imp 374 380
imp 381 6
* 287 230
s 383
= 12 384
imp 385 6
all 386
imp 387 6
v n16
* 2 384
+ 390 10
= 389 391
imp 392 6
all 393
imp 394 6
imp 395 6
imp 388 396
imp 397 6
v n17
= 38 399
imp 400 6
all 401
imp 402 6
imp 403 309
imp 403 6
v n19
+ 406 315
= 314 407
imp 408 6
all 409
imp 410 6
imp 411 6
all 412
imp 413 6
imp 414 6
all 415
imp 416 6
imp 417 327
imp 417 6
imp 419 330
imp 420 6
imp 418 421
imp 422 6
imp 405 423
imp 424 6
imp 404 425
imp 426 6
imp 427 6
imp 398 428
imp 429 6
imp 430 6
all 431
imp 432 6
imp 433 149
imp 434 6
imp 435 6
imp 113 436
imp 437 6
imp 438 6
all 439
imp 440 6
imp 441 6
all 442
imp 443 6
imp 222 444
all 445
imp 446 6
imp 382 447
imp 448 6
imp 449 6
imp 75 450
imp 451 6
imp 452 6
all 453
imp 454 6
imp 455 6
all 456
imp 457 6
= 32 30
imp 459 309
+ 31 2
= 461 32
imp 462 6
all 463
imp 464 6
= 12 32
imp 466 6
all 467
imp 468 6
* 32 0
+ 470 2
= 471 200
imp 472 6
imp 469 473
imp 474 6
imp 475 6
all 476
imp 477 6
imp 465 478
imp 479 6
imp 460 480
imp 481 6
= 2 30
imp 459 483
* 32 10
+ 485 2
= 486 288
imp 487 6
imp 469 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 465 493
imp 494 6
imp 484 495
imp 496 6
+ 2 2
= 130 498
imp 499 6
all 500
imp 501 6
= 0 31
imp 502 503
imp 502 6
= 0 32
imp 505 506
imp 507 6
imp 504 508
imp 509 6
imp 510 6
imp 497 511
imp 512 6
imp 513 6
imp 482 514
imp 515 6
imp 516 6
all 517
imp 518 6
imp 519 6
all 520
imp 521 6
s 32
* 523 10
+ 13 524
* 0 4
* 523 2
+ 526 527
= 525 528
imp 529 6
all 530
imp 531 6
imp 532 6
all 533
imp 534 6
imp 522 535
imp 458 536
imp 369 537
imp 264 538
imp 199 539
all 540
all 541
all 542
all 543
all 544
imp 174 545
imp 60 546
all 547
all 548
all 549
all 550
all 551
all 552"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl)
    (Derives.app (by rfl) JacobiFullLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation)
    primeListDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiLinks
#print axioms Peanlib.JacobiLinks.primeListDerivation
#print axioms Peanlib.JacobiLinks.fullTargetExact
#print axioms Peanlib.JacobiLinks.fullDerivation
#print axioms Peanlib.JacobiLinks.fullPA
#print axioms Peanlib.JacobiLinks.exportedNegative
