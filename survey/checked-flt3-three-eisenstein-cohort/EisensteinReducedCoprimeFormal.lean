import Replay
import EisensteinReducedCoprimeLinked
import EisensteinFactorPairLinked
import EisensteinGcdAppsFormal
import EisensteinDomainLinked
import EisensteinLambdaPrimeLinked
import EisensteinCoprimeLinked
namespace Peanlib.EisensteinReducedCoprimeFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (EisensteinReducedCoprimeLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n11
v n3
* 0 1
v n10
v n2
* 3 4
+ 2 5
v n8
v n1
* 7 8
v n9
v n0
* 10 11
+ 9 12
+ 6 13
z
s 15
+ 14 16
* 3 1
* 0 4
+ 18 19
* 10 8
* 7 11
+ 21 22
+ 20 23
+ 24 15
= 17 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
+ 34 15
* 3 8
* 0 11
+ 36 37
* 7 1
* 10 4
+ 39 40
+ 38 41
+ 42 23
+ 43 16
= 35 44
bot
imp 45 46
imp 26 47
imp 48 46
imp 49 46
all 50
imp 51 46
imp 52 46
all 53
imp 54 46
imp 55 46
all 56
imp 57 46
imp 58 46
all 59
imp 60 46
v n6
+ 14 62
v n7
+ 24 64
= 63 65
v n4
+ 34 67
v n5
+ 43 69
= 68 70
imp 71 46
imp 66 72
imp 73 46
imp 74 46
all 75
imp 76 46
imp 77 46
all 78
imp 79 46
imp 80 46
all 81
imp 82 46
imp 83 46
all 84
imp 85 46
* 15 1
* 16 4
+ 87 88
* 15 8
* 16 11
+ 90 91
+ 89 92
+ 93 62
* 16 1
* 15 4
+ 95 96
* 16 8
* 15 11
+ 98 99
+ 97 100
+ 101 64
= 94 102
+ 92 97
+ 104 92
+ 105 67
+ 100 89
+ 107 100
+ 108 69
= 106 109
imp 110 46
imp 103 111
imp 112 46
imp 113 46
all 114
imp 115 46
imp 116 46
all 117
imp 118 46
imp 119 46
all 120
imp 121 46
imp 122 46
all 123
imp 124 46
imp 125 46
+ 14 15
+ 24 16
= 127 128
+ 43 15
= 35 130
imp 131 46
imp 129 132
imp 133 46
imp 134 46
all 135
imp 136 46
imp 137 46
all 138
imp 139 46
imp 140 46
all 141
imp 142 46
imp 143 46
all 144
imp 145 46
imp 126 146
imp 86 147
imp 61 148
all 149
all 150
all 151
all 152
all 153
all 154
all 155
all 156
v n23
* 64 158
v n22
* 62 160
+ 159 161
v n21
* 67 163
v n20
* 69 165
+ 164 166
+ 162 167
v n19
* 1 169
v n18
* 4 171
+ 170 172
v n17
* 11 174
v n16
* 8 176
+ 175 177
+ 173 178
+ 168 179
+ 180 15
* 62 158
* 64 160
+ 182 183
* 69 163
* 67 165
+ 185 186
+ 184 187
* 4 169
* 1 171
+ 189 190
* 8 174
* 11 176
+ 192 193
+ 191 194
+ 188 195
+ 196 16
= 181 197
* 64 163
* 62 165
+ 199 200
* 69 158
* 67 160
+ 202 203
+ 201 204
+ 205 167
* 1 174
* 4 176
+ 207 208
* 8 169
* 11 171
+ 210 211
+ 209 212
+ 213 178
+ 206 214
+ 215 15
* 62 163
* 64 165
+ 217 218
* 67 158
* 69 160
+ 220 221
+ 219 222
+ 223 187
* 4 174
* 1 176
+ 225 226
* 11 169
* 8 171
+ 228 229
+ 227 230
+ 231 194
+ 224 232
+ 233 15
= 216 234
imp 235 46
imp 198 236
imp 237 46
imp 238 46
all 239
imp 240 46
imp 241 46
all 242
imp 243 46
imp 244 46
all 245
imp 246 46
imp 247 46
all 248
imp 249 46
imp 250 46
all 251
imp 252 46
imp 253 46
all 254
imp 255 46
imp 256 46
all 257
imp 258 46
imp 259 46
all 260
imp 261 46
v n15
* 15 263
v n14
* 16 265
+ 264 266
v n13
* 15 268
v n12
* 15 270
+ 269 271
+ 267 272
+ 171 273
+ 14 274
* 16 263
* 15 265
+ 276 277
+ 278 272
+ 169 279
+ 24 280
= 275 281
* 16 270
+ 269 283
+ 264 277
+ 284 285
+ 286 272
+ 176 287
+ 34 288
* 16 268
+ 290 271
+ 291 285
+ 292 272
+ 174 293
+ 43 294
= 289 295
imp 296 46
imp 282 297
imp 298 46
imp 299 46
all 300
imp 301 46
imp 302 46
all 303
imp 304 46
imp 305 46
all 306
imp 307 46
imp 308 46
all 309
imp 310 46
* 64 1
* 62 4
+ 312 313
* 67 8
* 69 11
+ 315 316
+ 314 317
+ 285 291
+ 171 319
+ 318 320
* 62 1
* 64 4
+ 322 323
* 69 8
* 67 11
+ 325 326
+ 324 327
+ 285 284
+ 169 329
+ 328 330
= 321 331
* 64 8
* 62 11
+ 333 334
* 69 1
* 67 4
+ 336 337
+ 335 338
+ 339 317
+ 272 267
+ 341 291
+ 176 342
+ 340 343
* 62 8
* 64 11
+ 345 346
* 67 1
* 69 4
+ 348 349
+ 347 350
+ 351 327
+ 272 278
+ 353 284
+ 174 354
+ 352 355
= 344 356
imp 357 46
imp 332 358
imp 359 46
imp 360 46
all 361
imp 362 46
imp 363 46
all 364
imp 365 46
imp 366 46
all 367
imp 368 46
imp 369 46
all 370
imp 371 46
* 64 263
* 62 265
+ 373 374
* 67 268
* 69 270
+ 376 377
+ 375 378
* 1 0
* 4 3
+ 380 381
* 11 10
* 8 7
+ 383 384
+ 382 385
+ 379 386
+ 387 15
* 62 263
* 64 265
+ 389 390
* 69 268
* 67 270
+ 392 393
+ 391 394
* 4 0
* 1 3
+ 396 397
* 8 10
* 11 7
+ 399 400
+ 398 401
+ 395 402
+ 403 16
= 388 404
* 64 268
* 62 270
+ 406 407
* 69 263
* 67 265
+ 409 410
+ 408 411
+ 412 378
* 1 10
* 4 7
+ 414 415
* 8 0
* 11 3
+ 417 418
+ 416 419
+ 420 385
+ 413 421
+ 422 15
* 62 268
* 64 270
+ 424 425
* 67 263
* 69 265
+ 427 428
+ 426 429
+ 430 394
* 4 10
* 1 7
+ 432 433
* 11 0
* 8 3
+ 435 436
+ 434 437
+ 438 401
+ 431 439
+ 440 15
= 423 441
imp 442 46
imp 405 443
imp 444 46
imp 445 46
all 446
imp 447 46
imp 448 46
all 449
imp 450 46
imp 451 46
all 452
imp 453 46
imp 454 46
all 455
imp 456 46
imp 457 46
all 458
imp 459 46
imp 460 46
all 461
imp 462 46
imp 463 46
all 464
imp 465 46
imp 466 46
all 467
imp 468 46
imp 126 469
imp 372 470
imp 311 471
imp 262 472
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
all 483
all 484
all 485
all 486
all 487
all 488
+ 278 284
+ 171 490
+ 318 491
+ 267 291
+ 169 493
+ 328 494
= 492 495
+ 291 278
+ 497 284
+ 176 498
+ 340 499
+ 284 267
+ 501 291
+ 174 502
+ 352 503
= 500 504
imp 505 46
imp 496 506
imp 507 46
imp 508 46
all 509
imp 510 46
imp 511 46
all 512
imp 513 46
imp 514 46
all 515
imp 516 46
imp 517 46
all 518
imp 519 46
imp 520 470
imp 311 521
imp 262 522
all 523
all 524
all 525
all 526
all 527
all 528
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
+ 14 320
+ 24 330
= 540 541
+ 34 343
+ 43 355
= 543 544
imp 545 46
imp 542 546
imp 547 46
imp 548 46
all 549
imp 550 46
imp 551 46
all 552
imp 553 46
imp 554 46
all 555
imp 556 46
imp 557 46
all 558
imp 559 46
imp 560 521
imp 262 561
all 562
all 563
all 564
all 565
all 566
all 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
all 576
all 577
imp 578 46
imp 539 579
imp 580 46
imp 581 46
imp 489 582
imp 583 46
imp 584 46
imp 157 585
imp 586 46"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : EisensteinReducedCoprimeLinked.target = (.imp EisensteinFactorPairLinked.target (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget (.imp EisensteinDomainLinked.target (.imp EisensteinLambdaPrimeLinked.target (.imp EisensteinCoprimeLinked.target fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp EisensteinFactorPairLinked.target (.imp Peanlib.EisensteinGcdAppsFormal.fullTarget (.imp EisensteinDomainLinked.target (.imp EisensteinLambdaPrimeLinked.target (.imp EisensteinCoprimeLinked.target fullTarget))))) := terminalExact ▸ EisensteinReducedCoprimeLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := EisensteinFactorPairLinked.target)
    EisensteinFactorPairLinked.paProof.2.1 h0 EisensteinFactorPairLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.EisensteinGcdAppsFormal.fullTarget)
    Peanlib.EisensteinGcdAppsFormal.fullPA.2.1 h1 Peanlib.EisensteinGcdAppsFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := EisensteinDomainLinked.target)
    EisensteinDomainLinked.paProof.2.1 h2 EisensteinDomainLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := EisensteinLambdaPrimeLinked.target)
    EisensteinLambdaPrimeLinked.paProof.2.1 h3 EisensteinLambdaPrimeLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := EisensteinCoprimeLinked.target)
    EisensteinCoprimeLinked.paProof.2.1 h4 EisensteinCoprimeLinked.paProof.2.2
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.EisensteinReducedCoprimeFormal

#print axioms Peanlib.EisensteinReducedCoprimeFormal.fullTargetExact
#print axioms Peanlib.EisensteinReducedCoprimeFormal.fullDerivation
#print axioms Peanlib.EisensteinReducedCoprimeFormal.fullPA
#print axioms Peanlib.EisensteinReducedCoprimeFormal.exportedNegative
