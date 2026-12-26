import Replay
import PellFundGenerationAdvanceLinked
import PellFundDescStepFormal
import PellPowerGraphFormal
namespace Peanlib.PellFundGenerationAdvanceFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellFundGenerationAdvanceLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n10
v n9
* 0 1
z
= 2 3
v n8
v n7
* 5 6
= 7 3
v n6
v n5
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
v n13
* 54 54
* 37 37
+ 61 62
* 60 63
v n14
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
v n12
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
* 83 50
= 110 3
* 51 54
= 112 3
* 83 83
+ 114 57
+ 58 61
* 1 116
* 54 51
+ 118 112
* 0 119
+ 117 120
+ 115 121
+ 122 3
* 50 83
+ 124 110
* 0 116
* 1 119
+ 126 127
+ 125 128
+ 129 32
= 123 130
s 83
+ 132 37
= 133 10
imp 134 40
all 135
imp 136 40
+ 51 37
= 138 50
imp 139 40
all 140
imp 141 40
= 91 37
+ 51 54
= 144 3
imp 145 40
s 54
+ 147 37
= 148 51
imp 149 40
all 150
imp 151 40
v n15
* 153 67
+ 74 154
+ 59 155
+ 156 3
* 153 63
+ 158 68
+ 73 159
+ 160 32
= 157 161
s 50
+ 163 37
= 164 83
imp 165 40
all 166
imp 167 40
+ 54 37
= 169 51
imp 170 40
all 171
imp 172 40
+ 50 51
= 174 83
+ 10 83
= 169 176
imp 177 40
all 178
imp 179 40
+ 32 3
* 181 181
+ 182 32
+ 3 3
* 184 184
+ 185 3
+ 183 186
* 187 187
+ 188 183
s 189
+ 190 37
* 32 54
s 192
= 191 193
imp 194 40
all 195
imp 196 40
* 37 193
+ 198 189
= 51 199
imp 200 40
all 201
imp 202 40
imp 203 40
imp 197 204
imp 205 40
+ 6 9
* 207 207
+ 208 6
* 176 176
+ 210 10
+ 209 211
* 212 212
+ 213 209
s 214
+ 215 37
* 163 54
s 217
= 216 218
imp 219 40
all 220
imp 221 40
* 37 218
+ 223 214
= 51 224
imp 225 40
all 226
imp 227 40
imp 228 40
imp 222 229
imp 230 40
= 164 9
imp 232 40
all 233
imp 234 40
s 51
+ 236 37
* 163 83
s 238
= 237 239
imp 240 40
all 241
imp 242 40
* 37 239
+ 244 51
= 10 245
imp 246 40
all 247
imp 248 40
imp 249 40
imp 243 250
imp 251 40
s 163
* 253 83
s 254
= 148 255
imp 256 40
all 257
imp 258 40
* 37 255
+ 260 54
= 10 261
imp 262 40
all 263
imp 264 40
imp 265 40
imp 259 266
imp 267 40
= 1 214
* 174 174
+ 270 50
* 169 169
+ 272 54
+ 271 273
* 274 274
+ 275 271
= 5 276
v n27
* 6 278
v n26
* 9 280
+ 279 281
v n29
v n25
* 10 284
v n24
* 83 286
+ 285 287
* 283 288
v n28
* 83 284
* 10 286
+ 291 292
* 290 293
+ 289 294
+ 282 295
+ 296 51
* 9 278
* 6 280
+ 298 299
* 290 288
* 283 293
+ 301 302
+ 300 303
+ 304 50
= 297 305
* 6 284
* 9 286
+ 307 308
* 10 278
* 83 280
+ 310 311
+ 309 312
+ 313 37
* 9 284
* 6 286
+ 315 316
* 83 278
* 10 280
+ 318 319
+ 317 320
+ 321 54
= 314 322
imp 323 40
imp 56 324
imp 325 40
imp 326 40
imp 306 327
imp 328 40
imp 329 40
imp 53 330
imp 331 40
imp 332 40
imp 277 333
imp 334 40
imp 335 40
imp 269 336
imp 337 40
imp 338 40
all 339
imp 340 40
imp 341 40
all 342
imp 343 40
imp 344 40
all 345
imp 346 40
imp 347 40
all 348
imp 349 40
imp 350 40
all 351
imp 352 40
imp 353 40
all 354
imp 355 40
imp 356 40
all 357
imp 358 40
imp 359 40
all 360
imp 361 40
imp 268 362
imp 252 363
imp 235 364
all 365
all 366
all 367
imp 368 40
imp 231 369
imp 370 40
imp 371 40
imp 206 372
imp 373 40
imp 374 40
all 375
imp 376 40
imp 377 40
all 378
imp 379 40
imp 380 40
imp 180 381
imp 382 40
imp 383 40
all 384
imp 385 40
imp 175 386
imp 173 387
imp 168 388
imp 162 389
imp 56 390
imp 53 391
all 392
all 393
all 394
all 395
imp 152 396
all 397
+ 9 10
= 169 399
imp 400 40
all 401
imp 402 40
+ 5 6
* 404 404
+ 405 5
* 399 399
+ 407 9
+ 406 408
* 409 409
+ 410 406
s 411
+ 412 37
= 413 218
imp 414 40
all 415
imp 416 40
+ 223 411
= 51 418
imp 419 40
all 420
imp 421 40
imp 422 40
imp 417 423
imp 424 40
v n22
* 6 426
v n21
* 9 428
+ 427 429
v n20
* 10 431
v n19
* 83 433
+ 432 434
* 286 435
v n23
* 83 431
* 10 433
+ 438 439
* 437 440
+ 436 441
+ 430 442
+ 443 51
* 9 426
* 6 428
+ 445 446
* 437 435
* 286 440
+ 448 449
+ 447 450
+ 451 50
= 444 452
* 6 431
* 9 433
+ 454 455
* 10 426
* 83 428
+ 457 458
+ 456 459
+ 460 37
* 9 431
* 6 433
+ 462 463
* 83 426
* 10 428
+ 465 466
+ 464 467
+ 468 54
= 461 469
imp 470 40
imp 56 471
imp 472 40
imp 473 40
imp 453 474
imp 475 40
imp 476 40
imp 53 477
imp 478 40
imp 479 40
imp 277 480
imp 481 40
imp 482 40
imp 269 483
imp 484 40
imp 485 40
all 486
imp 487 40
imp 488 40
all 489
imp 490 40
imp 491 40
all 492
imp 493 40
imp 494 40
all 495
imp 496 40
imp 497 40
all 498
imp 499 40
imp 500 40
all 501
imp 502 40
imp 503 40
all 504
imp 505 40
imp 506 40
all 507
imp 508 40
imp 268 509
imp 252 510
imp 235 511
all 512
all 513
all 514
imp 515 40
imp 425 516
imp 517 40
imp 518 40
imp 206 519
imp 520 40
imp 521 40
all 522
imp 523 40
imp 524 40
all 525
imp 526 40
imp 527 40
imp 403 528
imp 529 40
imp 530 40
all 531
imp 532 40
imp 398 533
imp 146 534
imp 143 535
imp 142 536
imp 137 537
imp 131 538
imp 113 539
imp 111 540
imp 109 541
imp 34 542
imp 12 543
imp 8 544
imp 4 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundGenerationAdvanceLinked.target = (.imp Peanlib.PellFundDescStepFormal.fullTarget (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellFundDescStepFormal.fullTarget (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := terminalExact ▸ PellFundGenerationAdvanceLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellFundDescStepFormal.fullTarget)
    Peanlib.PellFundDescStepFormal.fullPA.2.1 h0 Peanlib.PellFundDescStepFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h1 Peanlib.PellPowerGraphFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundGenerationAdvanceFormal
#print axioms Peanlib.PellFundGenerationAdvanceFormal.fullTargetExact
#print axioms Peanlib.PellFundGenerationAdvanceFormal.fullDerivation
#print axioms Peanlib.PellFundGenerationAdvanceFormal.fullPA
#print axioms Peanlib.PellFundGenerationAdvanceFormal.exportedNegative
