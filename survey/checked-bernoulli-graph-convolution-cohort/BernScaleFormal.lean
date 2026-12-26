import Replay
import BernScaleLinked
import BernQuotLinked
namespace Peanlib.BernScaleFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (BernScaleLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n10
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
v n3
* 31 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
v n4
* 2 42
+ 48 14
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
* 31 14
s 57
+ 58 2
s 31
* 60 40
s 61
= 59 62
imp 63 6
all 64
imp 65 6
* 2 62
+ 67 57
= 47 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 66 73
imp 74 6
imp 56 75
imp 37 76
all 77
all 78
v n8
s 80
* 81 14
s 82
= 3 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 0
= 21 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 79 97
imp 98 6
imp 99 6
imp 30 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
v n9
s 109
= 32 110
imp 111 6
all 112
imp 113 6
imp 114 76
all 115
all 116
s 47
+ 118 2
v n7
s 120
s 121
* 122 14
s 123
= 119 124
imp 125 6
all 126
imp 127 6
* 2 124
+ 129 47
= 21 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 128 135
imp 136 6
imp 137 6
imp 117 138
imp 139 6
imp 140 6
imp 30 141
imp 142 6
imp 143 6
all 144
imp 145 6
imp 146 6
all 147
imp 148 6
s 4
s 150
+ 151 2
= 152 0
imp 153 6
all 154
imp 155 6
= 2 10
imp 156 157
+ 0 2
= 159 150
imp 160 6
all 161
imp 162 6
+ 80 40
= 164 110
v n14
s 166
= 32 167
imp 168 6
all 169
imp 170 6
imp 171 76
all 172
all 173
v n12
s 175
s 176
* 177 14
s 178
= 3 179
imp 180 6
all 181
imp 182 6
* 2 179
+ 184 0
= 21 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 183 190
imp 191 6
imp 192 6
imp 174 193
imp 194 6
imp 195 6
imp 30 196
imp 197 6
imp 198 6
all 199
imp 200 6
imp 201 6
all 202
imp 203 6
v n13
= 32 205
imp 206 6
all 207
imp 208 6
imp 209 76
all 210
all 211
v n11
s 213
* 214 14
s 215
= 119 216
imp 217 6
all 218
imp 219 6
* 2 216
+ 221 47
= 21 222
imp 223 6
all 224
imp 225 6
imp 226 6
imp 220 227
imp 228 6
imp 229 6
imp 212 230
imp 231 6
imp 232 6
imp 30 233
imp 234 6
imp 235 6
all 236
imp 237 6
imp 238 6
all 239
imp 240 6
= 32 80
imp 242 6
all 243
imp 244 6
imp 245 76
all 246
all 247
s 40
+ 249 2
* 150 14
s 251
= 250 252
imp 253 6
all 254
imp 255 6
* 2 252
+ 257 40
= 21 258
imp 259 6
all 260
imp 261 6
imp 262 6
imp 256 263
imp 264 6
imp 265 6
imp 248 266
imp 267 6
imp 268 6
imp 30 269
imp 270 6
imp 271 6
all 272
imp 273 6
imp 274 6
all 275
imp 276 6
* 14 2
* 278 47
= 279 21
imp 280 6
imp 277 281
imp 282 6
imp 283 6
imp 241 284
imp 285 6
imp 286 6
imp 204 287
imp 288 6
imp 289 6
imp 165 290
imp 291 6
imp 292 6
all 293
imp 294 6
imp 295 6
all 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 163 304
imp 305 6
imp 158 306
imp 307 6
= 32 166
imp 309 6
all 310
imp 311 6
imp 312 76
all 313
all 314
+ 150 2
* 176 14
s 317
= 316 318
imp 319 6
all 320
imp 321 6
* 2 318
+ 323 4
= 21 324
imp 325 6
all 326
imp 327 6
imp 328 6
imp 322 329
imp 330 6
imp 331 6
imp 315 332
imp 333 6
imp 334 6
imp 30 335
imp 336 6
imp 337 6
all 338
imp 339 6
imp 340 6
all 341
imp 342 6
s 205
= 32 344
imp 345 6
all 346
imp 347 6
imp 348 76
all 349
all 350
s 214
* 352 14
s 353
= 3 354
imp 355 6
all 356
imp 357 6
* 2 354
+ 359 0
= 21 360
imp 361 6
all 362
imp 363 6
imp 364 6
imp 358 365
imp 366 6
imp 367 6
imp 351 368
imp 369 6
imp 370 6
imp 30 371
imp 372 6
imp 373 6
all 374
imp 375 6
imp 376 6
all 377
imp 378 6
= 21 10
= 14 10
imp 380 381
+ 11 2
= 383 40
imp 384 6
all 385
imp 386 6
= 39 47
imp 388 6
all 389
imp 390 6
* 40 21
+ 392 2
= 393 47
imp 394 6
imp 391 395
imp 396 6
imp 397 6
all 398
imp 399 6
imp 387 400
imp 401 6
imp 382 402
imp 403 6
s 33
s 405
+ 406 2
= 407 109
imp 408 6
all 409
imp 410 6
imp 411 157
+ 109 2
= 413 405
imp 414 6
all 415
imp 416 6
+ 175 40
= 418 344
v n18
s 420
= 32 421
imp 422 6
all 423
imp 424 6
imp 425 76
all 426
all 427
v n16
s 429
s 430
* 431 14
s 432
= 3 433
imp 434 6
all 435
imp 436 6
* 2 433
+ 438 0
= 21 439
imp 440 6
all 441
imp 442 6
imp 443 6
imp 437 444
imp 445 6
imp 446 6
imp 428 447
imp 448 6
imp 449 6
imp 30 450
imp 451 6
imp 452 6
all 453
imp 454 6
imp 455 6
all 456
imp 457 6
v n17
= 32 459
imp 460 6
all 461
imp 462 6
imp 463 76
all 464
all 465
v n15
s 467
* 468 14
s 469
= 119 470
imp 471 6
all 472
imp 473 6
* 2 470
+ 475 47
= 21 476
imp 477 6
all 478
imp 479 6
imp 480 6
imp 474 481
imp 482 6
imp 483 6
imp 466 484
imp 485 6
imp 486 6
imp 30 487
imp 488 6
imp 489 6
all 490
imp 491 6
imp 492 6
all 493
imp 494 6
imp 495 284
imp 496 6
imp 497 6
imp 458 498
imp 499 6
imp 500 6
imp 419 501
imp 502 6
imp 503 6
all 504
imp 505 6
imp 506 6
all 507
imp 508 6
imp 509 6
all 510
imp 511 6
imp 512 6
all 513
imp 514 6
imp 417 515
imp 516 6
imp 412 517
imp 518 6
= 120 278
imp 520 6
imp 519 521
imp 522 6
imp 523 6
imp 404 524
imp 525 6
imp 526 6
imp 379 527
imp 528 6
imp 529 6
imp 343 530
imp 531 6
imp 532 6
all 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
imp 541 6
all 542
imp 543 6
* 40 14
* 21 2
= 545 546
imp 544 547
imp 308 548
imp 149 549
imp 108 550
imp 9 551
all 552
all 553
all 554
all 555
all 556
all 557"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernScaleLinked.target = (.imp BernQuotLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp BernQuotLinked.target fullTarget) := terminalExact ▸ BernScaleLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := BernQuotLinked.target)
    BernQuotLinked.paProof.2.1 h0 BernQuotLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernScaleFormal
#print axioms Peanlib.BernScaleFormal.fullTargetExact
#print axioms Peanlib.BernScaleFormal.fullDerivation
#print axioms Peanlib.BernScaleFormal.fullPA
#print axioms Peanlib.BernScaleFormal.exportedNegative
