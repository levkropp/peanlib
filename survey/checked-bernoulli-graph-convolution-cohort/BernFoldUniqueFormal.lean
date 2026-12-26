import Replay
import BernFoldUniqueLinked
import BernTermUniqueFormal
import BernZeroLinked
import BernPeelLinked
namespace Peanlib.BernFoldUniqueFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (BernFoldUniqueLinked.target)))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n4
s 22
+ 23 2
v n5
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n6
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
* 52 22
s 53
= 50 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 25 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n12
* 26 68
s 69
= 50 70
imp 71 8
all 72
imp 73 8
v n13
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
s 1
+ 85 2
= 86 6
imp 87 8
all 88
imp 89 8
+ 13 1
= 12 91
imp 92 8
all 93
imp 94 8
imp 95 8
imp 90 96
imp 97 8
v n19
= 50 99
imp 100 8
all 101
imp 102 8
* 49 51
s 104
= 43 105
imp 106 8
all 107
imp 108 8
* 2 105
+ 110 4
= 22 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
* 49 4
s 119
+ 120 2
s 49
* 122 51
s 123
= 121 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 119
= 22 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 128 135
imp 136 8
imp 118 137
imp 103 138
all 139
all 140
s 44
+ 142 2
v n17
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 44
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 141 161
imp 162 8
imp 163 8
imp 98 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
s 75
= 50 173
imp 174 8
all 175
imp 176 8
imp 177 138
all 178
all 179
+ 26 2
v n11
s 182
s 183
* 184 4
s 185
= 181 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 25
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
imp 199 8
imp 180 200
imp 201 8
imp 202 8
imp 98 203
imp 204 8
imp 205 8
all 206
imp 207 8
imp 208 8
all 209
imp 210 8
= 12 0
= 4 0
imp 212 213
= 3 51
imp 215 8
all 216
imp 217 8
= 43 22
imp 219 8
all 220
imp 221 8
* 51 12
+ 223 2
= 224 22
imp 225 8
imp 222 226
imp 227 8
imp 228 8
all 229
imp 230 8
imp 218 231
imp 232 8
imp 214 233
imp 234 8
v n15
s 236
s 237
+ 238 2
v n9
= 239 240
imp 241 8
all 242
imp 243 8
= 2 0
imp 244 245
+ 240 2
= 247 237
imp 248 8
all 249
imp 250 8
+ 68 51
v n18
s 253
= 252 254
v n23
s 256
= 50 257
imp 258 8
all 259
imp 260 8
imp 261 138
all 262
all 263
v n21
s 265
s 266
* 267 4
s 268
= 181 269
imp 270 8
all 271
imp 272 8
* 2 269
+ 274 25
= 12 275
imp 276 8
all 277
imp 278 8
imp 279 8
imp 273 280
imp 281 8
imp 282 8
imp 264 283
imp 284 8
imp 285 8
imp 98 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
= 50 144
imp 295 8
all 296
imp 297 8
imp 298 138
all 299
all 300
* 237 4
s 302
= 24 303
imp 304 8
all 305
imp 306 8
* 2 303
+ 308 22
= 12 309
imp 310 8
all 311
imp 312 8
imp 313 8
imp 307 314
imp 315 8
imp 316 8
imp 301 317
imp 318 8
imp 319 8
imp 98 320
imp 321 8
imp 322 8
all 323
imp 324 8
imp 325 8
all 326
imp 327 8
v n8
= 50 329
imp 330 8
all 331
imp 332 8
imp 333 138
all 334
all 335
+ 52 2
* 142 4
s 338
= 337 339
imp 340 8
all 341
imp 342 8
* 2 339
+ 344 51
= 12 345
imp 346 8
all 347
imp 348 8
imp 349 8
imp 343 350
imp 351 8
imp 352 8
imp 336 353
imp 354 8
imp 355 8
imp 98 356
imp 357 8
imp 358 8
all 359
imp 360 8
imp 361 8
all 362
imp 363 8
* 4 2
* 365 22
= 366 12
imp 367 8
imp 364 368
imp 369 8
imp 370 8
imp 328 371
imp 372 8
imp 373 8
imp 294 374
imp 375 8
imp 376 8
imp 255 377
imp 378 8
imp 379 8
all 380
imp 381 8
imp 382 8
all 383
imp 384 8
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 251 391
imp 392 8
imp 246 393
imp 394 8
= 22 365
imp 396 8
imp 395 397
imp 398 8
imp 399 8
imp 235 400
imp 401 8
imp 402 8
imp 211 403
imp 404 8
imp 405 8
imp 172 406
imp 407 8
imp 408 8
all 409
imp 410 8
imp 411 8
all 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
* 2 4
= 12 421
imp 422 8
imp 420 423
imp 424 8
imp 425 8
imp 84 426
imp 427 8
imp 428 8
all 429
imp 430 8
imp 431 8
all 432
imp 433 8
+ 12 4
s 435
+ 436 2
s 52
* 438 22
s 439
= 437 440
imp 441 8
all 442
imp 443 8
* 2 440
+ 445 435
= 25 446
imp 447 8
all 448
imp 449 8
imp 450 8
imp 444 451
imp 452 8
imp 453 8
imp 434 454
imp 455 8
imp 456 8
imp 67 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 48 465
all 466
imp 467 8
imp 41 468
imp 469 8
imp 470 8
imp 21 471
imp 472 8
imp 473 8
all 474
imp 475 8
imp 476 8
all 477
imp 478 8
= 337 28
imp 480 8
all 481
imp 482 8
+ 33 51
= 12 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 483 489
imp 490 8
imp 491 468
imp 492 8
imp 493 8
imp 21 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 499 8
all 500
imp 501 8
= 4 2
imp 502 503
imp 479 504
all 505
all 506
all 507
all 508
all 509
all 510"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernFoldUniqueLinked.target = (.imp Peanlib.BernTermUniqueFormal.fullTarget (.imp BernZeroLinked.target (.imp BernPeelLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernTermUniqueFormal.fullTarget (.imp BernZeroLinked.target (.imp BernPeelLinked.target fullTarget))) := terminalExact ▸ BernFoldUniqueLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernTermUniqueFormal.fullTarget)
    Peanlib.BernTermUniqueFormal.fullPA.2.1 h0 Peanlib.BernTermUniqueFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := BernZeroLinked.target)
    BernZeroLinked.paProof.2.1 h1 BernZeroLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := BernPeelLinked.target)
    BernPeelLinked.paProof.2.1 h2 BernPeelLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernFoldUniqueFormal
#print axioms Peanlib.BernFoldUniqueFormal.fullTargetExact
#print axioms Peanlib.BernFoldUniqueFormal.fullDerivation
#print axioms Peanlib.BernFoldUniqueFormal.fullPA
#print axioms Peanlib.BernFoldUniqueFormal.exportedNegative
