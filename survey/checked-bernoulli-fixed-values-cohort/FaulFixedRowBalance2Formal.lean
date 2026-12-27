import Replay
import FaulFixedRowBalance2Linked
import FaulUniformTotalLinked
import FaulFixedRow2Formal
namespace Peanlib.FaulFixedRowBalance2Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulFixedRowBalance2Linked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n3
v n0
+ 0 1
z
s 3
s 4
s 5
s 6
s 7
= 2 8
bot
imp 9 10
all 11
imp 12 10
+ 4 1
v n1
* 4 15
s 16
= 14 17
imp 18 10
all 19
imp 20 10
v n2
* 1 17
+ 23 3
= 22 24
imp 25 10
all 26
imp 27 10
imp 28 10
imp 21 29
imp 30 10
v n4
s 32
+ 33 1
v n5
s 35
* 36 15
s 37
= 34 38
imp 39 10
all 40
imp 41 10
* 1 38
+ 43 32
= 22 44
imp 45 10
all 46
imp 47 10
imp 48 10
imp 42 49
imp 50 10
s 15
+ 52 1
v n6
= 53 54
imp 55 10
all 56
imp 57 10
s 22
+ 59 1
s 0
* 61 32
s 62
= 60 63
imp 64 10
all 65
imp 66 10
* 1 63
+ 68 22
= 35 69
imp 70 10
all 71
imp 72 10
imp 73 10
imp 67 74
imp 75 10
v n18
* 36 77
s 78
= 60 79
imp 80 10
all 81
imp 82 10
v n19
* 1 79
+ 85 22
= 84 86
imp 87 10
all 88
imp 89 10
imp 90 10
imp 83 91
imp 92 10
v n10
s 94
+ 95 1
= 96 35
imp 97 10
all 98
imp 99 10
= 1 3
imp 100 101
+ 35 1
= 103 94
imp 104 10
all 105
imp 106 10
v n8
+ 108 0
v n13
= 109 110
+ 5 1
= 112 17
imp 113 10
all 114
imp 115 10
+ 23 4
= 22 117
imp 118 10
all 119
imp 120 10
imp 121 10
imp 116 122
imp 123 10
= 60 77
imp 125 10
all 126
imp 127 10
* 59 0
s 129
= 53 130
imp 131 10
all 132
imp 133 10
* 1 130
+ 135 15
= 32 136
imp 137 10
all 138
imp 139 10
imp 140 10
imp 134 141
imp 142 10
* 59 15
s 144
+ 145 1
s 59
* 147 0
s 148
= 146 149
imp 150 10
all 151
imp 152 10
* 1 149
+ 154 144
= 32 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
imp 143 162
imp 128 163
all 164
all 165
+ 36 1
v n16
s 168
* 169 15
s 170
= 167 171
imp 172 10
all 173
imp 174 10
* 1 171
+ 176 35
= 22 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 175 182
imp 183 10
imp 184 10
imp 166 185
imp 186 10
imp 187 10
imp 124 188
imp 189 10
imp 190 10
all 191
imp 192 10
imp 193 10
all 194
imp 195 10
= 60 110
imp 197 10
all 198
imp 199 10
imp 200 163
all 201
all 202
v n11
s 204
* 205 15
s 206
= 34 207
imp 208 10
all 209
imp 210 10
* 1 207
+ 212 32
= 22 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
imp 220 10
imp 203 221
imp 222 10
imp 223 10
imp 124 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 229 10
all 230
imp 231 10
= 60 108
imp 233 10
all 234
imp 235 10
imp 236 163
all 237
all 238
+ 61 1
s 54
* 241 15
s 242
= 240 243
imp 244 10
all 245
imp 246 10
* 1 243
+ 248 0
= 22 249
imp 250 10
all 251
imp 252 10
imp 253 10
imp 247 254
imp 255 10
imp 256 10
imp 239 257
imp 258 10
imp 259 10
imp 124 260
imp 261 10
imp 262 10
all 263
imp 264 10
imp 265 10
all 266
imp 267 10
* 15 1
* 269 32
= 270 22
imp 271 10
imp 268 272
imp 273 10
imp 274 10
imp 232 275
imp 276 10
imp 277 10
imp 196 278
imp 279 10
imp 280 10
imp 111 281
imp 282 10
imp 283 10
all 284
imp 285 10
imp 286 10
all 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 107 295
imp 296 10
imp 102 297
imp 298 10
= 22 269
imp 300 10
imp 299 301
imp 302 10
imp 303 10
imp 93 304
imp 305 10
imp 306 10
all 307
imp 308 10
imp 309 10
all 310
imp 311 10
+ 22 15
s 313
+ 314 1
s 61
* 316 32
s 317
= 315 318
imp 319 10
all 320
imp 321 10
* 1 318
+ 323 313
= 35 324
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
imp 76 335
imp 336 10
imp 337 10
all 338
imp 339 10
imp 340 10
all 341
imp 342 10
imp 58 343
all 344
imp 345 10
imp 51 346
imp 347 10
imp 348 10
imp 31 349
imp 350 10
imp 351 10
all 352
imp 353 10
imp 354 10
all 355
imp 356 10
= 240 38
imp 358 10
all 359
imp 360 10
+ 43 0
= 22 362
imp 363 10
all 364
imp 365 10
imp 366 10
imp 361 367
imp 368 10
* 36 168
s 370
= 60 371
imp 372 10
all 373
imp 374 10
v n17
* 1 371
+ 377 22
= 376 378
imp 379 10
all 380
imp 381 10
imp 382 10
imp 375 383
imp 384 10
imp 385 304
imp 386 10
imp 387 10
all 388
imp 389 10
imp 390 10
all 391
imp 392 10
imp 393 332
imp 394 10
imp 395 10
imp 76 396
imp 397 10
imp 398 10
all 399
imp 400 10
imp 401 10
all 402
imp 403 10
imp 58 404
all 405
imp 406 10
imp 369 407
imp 408 10
imp 409 10
imp 31 410
imp 411 10
imp 412 10
all 413
imp 414 10
imp 415 10
all 416
imp 417 10
v n7
* 22 419
+ 1 420
= 15 421
imp 418 422
imp 357 423
imp 13 424
all 425
all 426
all 427
* 4 108
s 429
= 34 430
imp 431 10
all 432
imp 433 10
v n9
* 1 430
+ 436 32
= 435 437
imp 438 10
all 439
imp 440 10
imp 441 10
imp 434 442
imp 443 10
* 5 108
s 445
= 240 446
imp 447 10
all 448
imp 449 10
* 1 446
+ 451 0
= 435 452
imp 453 10
all 454
imp 455 10
imp 456 10
imp 450 457
imp 458 10
* 4 54
s 460
= 60 461
imp 462 10
all 463
imp 464 10
* 1 461
+ 466 22
= 419 467
imp 468 10
all 469
imp 470 10
imp 471 10
imp 465 472
imp 473 10
* 5 54
s 475
= 53 476
imp 477 10
all 478
imp 479 10
* 1 476
+ 481 15
= 419 482
imp 483 10
all 484
imp 485 10
imp 486 10
imp 480 487
imp 488 10
* 4 0
+ 3 490
* 5 22
+ 491 492
+ 3 16
* 5 1
+ 494 495
* 5 32
+ 496 497
= 493 498
imp 489 499
imp 474 500
imp 459 501
imp 444 502
imp 428 503
all 504
all 505
all 506
all 507
all 508
all 509
all 510
all 511
all 512"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRowBalance2Linked.target = (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulFixedRow2Formal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformTotalLinked.target (.imp Peanlib.FaulFixedRow2Formal.fullTarget fullTarget)) := terminalExact ▸ FaulFixedRowBalance2Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformTotalLinked.target)
    FaulUniformTotalLinked.paProof.2.1 h0 FaulUniformTotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow2Formal.fullTarget)
    Peanlib.FaulFixedRow2Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow2Formal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRowBalance2Formal
#print axioms Peanlib.FaulFixedRowBalance2Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRowBalance2Formal.fullDerivation
#print axioms Peanlib.FaulFixedRowBalance2Formal.fullPA
#print axioms Peanlib.FaulFixedRowBalance2Formal.exportedNegative
