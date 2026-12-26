import Replay
import QuadraticFormalLinks
import JacobiModLinked
open Peanis
namespace Peanlib.JacobiModLinks
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
def universalBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ _ _ _ => .bot) (fun a _ => a) (fun _ _ => .bot)
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p=>p) (fun _ rec p=>rec (implicationBody p)) n
def fullTarget : Form := discharge 1 JacobiModLinked.target
def expectedFullTarget : Form := peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
+ 33 4
* 40 6
+ 82 83
v n5
+ 85 26
* 40 2
+ 86 87
= 84 88
imp 89 10
all 90
imp 91 10
imp 92 10
all 93
imp 94 10
z
s 96
s 97
+ 98 2
= 99 33
imp 100 10
all 101
imp 102 10
* 6 2
= 104 40
imp 105 10
all 106
imp 107 10
= 2 97
imp 109 10
= 2 33
imp 110 111
imp 108 112
all 113
imp 114 10
imp 103 115
imp 116 10
= 26 96
= 6 96
imp 118 119
imp 118 10
v n9
* 122 6
+ 40 123
+ 33 14
* 122 2
+ 125 126
= 124 127
imp 128 10
all 129
imp 130 10
imp 131 10
all 132
imp 133 10
= 87 6
imp 135 10
all 136
imp 137 10
= 14 96
imp 138 139
imp 138 10
* 14 14
v n10
* 143 6
+ 142 144
* 143 2
+ 0 146
= 145 147
imp 148 10
all 149
imp 150 10
imp 151 10
all 152
imp 153 10
imp 154 10
all 155
imp 156 10
= 14 97
imp 157 158
imp 157 10
= 14 98
imp 160 161
imp 162 10
imp 159 163
imp 164 10
imp 141 165
imp 166 10
imp 140 167
imp 168 10
imp 169 10
imp 134 170
imp 171 10
imp 172 10
all 173
imp 174 10
imp 121 175
imp 176 10
imp 120 177
imp 178 10
= 2 96
imp 118 180
+ 26 123
+ 85 14
+ 183 126
= 182 184
imp 185 10
all 186
imp 187 10
imp 188 10
all 189
imp 190 10
imp 138 119
= 6 97
imp 157 193
= 6 98
imp 160 195
imp 196 10
imp 194 197
imp 198 10
imp 141 199
imp 200 10
imp 192 201
imp 202 10
imp 203 10
imp 191 204
imp 205 10
imp 206 10
all 207
imp 208 10
imp 121 209
imp 210 10
imp 181 211
imp 212 10
= 6 2
imp 213 214
imp 179 215
imp 117 216
imp 95 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
= 99 6
imp 226 10
all 227
imp 228 10
= 104 14
imp 230 10
all 231
imp 232 10
= 2 6
imp 110 234
imp 233 235
all 236
imp 237 10
imp 229 238
imp 239 10
imp 49 240
imp 30 241
all 242
all 243
* 97 6
s 245
= 99 246
imp 247 10
all 248
imp 249 10
* 2 246
+ 251 97
= 14 252
imp 253 10
all 254
imp 255 10
imp 256 10
imp 250 257
imp 258 10
s 85
+ 260 2
s 26
* 262 6
s 263
= 261 264
imp 265 10
all 266
imp 267 10
* 2 264
+ 269 85
= 14 270
imp 271 10
all 272
imp 273 10
imp 274 10
imp 268 275
imp 276 10
= 32 33
imp 278 10
all 279
imp 280 10
* 1 4
s 282
= 25 283
imp 284 10
all 285
imp 286 10
* 2 283
+ 288 14
= 85 289
imp 290 10
all 291
imp 292 10
imp 293 10
imp 287 294
imp 295 10
* 1 143
s 297
= 32 298
imp 299 10
all 300
imp 301 10
v n11
* 2 298
+ 304 6
= 303 305
imp 306 10
all 307
imp 308 10
imp 309 10
imp 302 310
imp 311 10
* 14 6
s 313
+ 314 2
s 1
* 316 4
s 317
= 315 318
imp 319 10
all 320
imp 321 10
* 2 318
+ 323 313
= 85 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 322 329
imp 330 10
imp 331 10
imp 312 332
imp 333 10
imp 334 10
imp 296 335
imp 336 10
imp 337 10
all 338
imp 339 10
imp 340 10
all 341
imp 342 10
imp 281 343
all 344
imp 345 10
imp 277 346
imp 347 10
imp 348 10
imp 259 349
imp 350 10
imp 351 10
all 352
imp 353 10
imp 354 10
all 355
imp 356 10
+ 303 40
* 4 6
+ 358 359
+ 122 143
* 4 2
+ 361 362
= 360 363
imp 364 10
all 365
imp 366 10
imp 367 10
all 368
imp 369 10
+ 5 2
= 371 264
imp 372 10
all 373
imp 374 10
+ 269 4
= 14 376
imp 377 10
all 378
imp 379 10
imp 380 10
imp 375 381
imp 382 10
* 5 303
s 384
= 32 385
imp 386 10
all 387
imp 388 10
v n12
* 2 385
+ 391 6
= 390 392
imp 393 10
all 394
imp 395 10
imp 396 10
imp 389 397
imp 398 10
imp 180 119
imp 180 10
v n18
* 0 6
+ 402 403
v n17
+ 405 14
* 0 2
+ 406 407
= 404 408
imp 409 10
all 410
imp 411 10
imp 412 10
all 413
imp 414 10
* 14 2
= 416 6
imp 417 10
all 418
imp 419 10
imp 420 139
imp 420 10
+ 142 359
+ 0 362
= 423 424
imp 425 10
all 426
imp 427 10
imp 428 10
all 429
imp 430 10
imp 431 10
all 432
imp 433 10
imp 434 158
imp 434 10
imp 436 161
imp 437 10
imp 435 438
imp 439 10
imp 422 440
imp 441 10
imp 421 442
imp 443 10
imp 444 10
imp 415 445
imp 446 10
imp 447 10
all 448
imp 449 10
imp 401 450
imp 451 10
imp 400 452
imp 453 10
imp 454 10
imp 399 455
imp 456 10
imp 457 10
all 458
imp 459 10
imp 460 332
imp 461 10
imp 462 10
imp 296 463
imp 464 10
imp 465 10
all 466
imp 467 10
imp 468 10
all 469
imp 470 10
imp 281 471
all 472
imp 473 10
imp 383 474
imp 475 10
imp 476 10
imp 259 477
imp 478 10
imp 479 10
all 480
imp 481 10
imp 482 10
all 483
imp 484 10
= 3 264
imp 486 10
all 487
imp 488 10
+ 269 0
= 14 490
imp 491 10
all 492
imp 493 10
imp 494 10
imp 489 495
imp 496 10
v n16
+ 498 403
v n15
+ 500 14
+ 501 407
= 499 502
imp 503 10
all 504
imp 505 10
imp 506 10
all 507
imp 508 10
imp 509 445
imp 510 10
imp 511 10
all 512
imp 513 10
imp 401 514
imp 515 10
imp 400 516
imp 517 10
imp 518 10
imp 399 519
imp 520 10
imp 521 10
all 522
imp 523 10
imp 524 332
imp 525 10
imp 526 10
imp 296 527
imp 528 10
imp 529 10
all 530
imp 531 10
imp 532 10
all 533
imp 534 10
imp 281 535
all 536
imp 537 10
imp 497 538
imp 539 10
imp 540 10
imp 259 541
imp 542 10
imp 543 10
all 544
imp 545 10
imp 546 10
all 547
imp 548 10
imp 549 214
imp 485 550
imp 370 551
imp 357 552
imp 244 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
imp 564 10
imp 225 565
imp 566 10
imp 567 10
imp 81 568
imp 569 10"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) JacobiModLinked.paProof.2.2 Peanlib.QuadraticLinks.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h=>nomatch h))
end
end Peanlib.JacobiModLinks
#print axioms Peanlib.JacobiModLinks.fullTargetExact
#print axioms Peanlib.JacobiModLinks.fullDerivation
#print axioms Peanlib.JacobiModLinks.fullPA
#print axioms Peanlib.JacobiModLinks.exportedNegative
