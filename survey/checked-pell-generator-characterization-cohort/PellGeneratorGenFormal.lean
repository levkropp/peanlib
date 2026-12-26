import Replay
import PellGeneratorGenLinked
import PellFullSignedGenerationFormal
import PellGeneratorPoszLinked
import PellGeneratorNegzFormal
namespace Peanlib.PellGeneratorGenFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (PellGeneratorGenLinked.target)))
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
v n7
+ 49 62
+ 63 10
+ 1 5
= 64 65
imp 66 39
all 67
imp 68 39
imp 42 69
imp 61 70
imp 12 71
imp 8 72
all 73
all 74
all 75
all 76
imp 77 39
imp 48 78
imp 79 39
imp 80 39
imp 42 81
imp 82 39
= 1 3
+ 32 3
* 85 85
+ 86 32
+ 3 3
* 88 88
+ 89 3
+ 87 90
* 91 91
+ 92 87
s 93
+ 94 10
* 32 9
s 96
= 95 97
imp 98 39
all 99
imp 100 39
* 10 97
+ 102 93
= 6 103
imp 104 39
all 105
imp 106 39
imp 107 39
imp 101 108
imp 109 39
v n6
+ 111 0
* 112 112
+ 113 111
* 65 65
+ 115 1
+ 114 116
* 117 117
+ 118 114
s 119
+ 120 10
s 49
* 122 9
s 123
= 121 124
imp 125 39
all 126
imp 127 39
* 10 124
+ 129 119
= 6 130
imp 131 39
all 132
imp 133 39
imp 134 39
imp 128 135
imp 136 39
s 5
+ 138 10
v n11
= 139 140
imp 141 39
all 142
imp 143 39
s 6
+ 145 10
* 138 1
s 147
= 146 148
imp 149 39
all 150
imp 151 39
* 10 148
+ 153 6
= 0 154
imp 155 39
all 156
imp 157 39
imp 158 39
imp 152 159
imp 160 39
s 138
* 162 1
s 163
= 44 164
imp 165 39
all 166
imp 167 39
* 10 164
+ 169 9
= 0 170
imp 171 39
all 172
imp 173 39
imp 174 39
imp 168 175
imp 176 39
+ 62 111
* 178 178
+ 179 62
+ 0 1
* 181 181
+ 182 0
+ 180 183
* 184 184
+ 185 180
= 51 186
+ 5 6
* 188 188
+ 189 5
+ 9 10
* 191 191
+ 192 9
+ 190 193
* 194 194
+ 195 190
= 49 196
v n26
* 62 198
v n25
* 111 200
+ 199 201
v n28
v n24
* 0 204
v n23
* 1 206
+ 205 207
* 203 208
v n27
* 1 204
* 0 206
+ 211 212
* 210 213
+ 209 214
+ 202 215
+ 216 6
* 111 198
* 62 200
+ 218 219
* 210 208
* 203 213
+ 221 222
+ 220 223
+ 224 5
= 217 225
* 62 204
* 111 206
+ 227 228
* 0 198
* 1 200
+ 230 231
+ 229 232
+ 233 10
* 111 204
* 62 206
+ 235 236
* 1 198
* 0 200
+ 238 239
+ 237 240
+ 241 9
= 234 242
imp 243 39
imp 12 244
imp 245 39
imp 246 39
imp 226 247
imp 248 39
imp 249 39
imp 8 250
imp 251 39
imp 252 39
imp 197 253
imp 254 39
imp 255 39
imp 187 256
imp 257 39
imp 258 39
all 259
imp 260 39
imp 261 39
all 262
imp 263 39
imp 264 39
all 265
imp 266 39
imp 267 39
all 268
imp 269 39
imp 270 39
all 271
imp 272 39
imp 273 39
all 274
imp 275 39
imp 276 39
all 277
imp 278 39
imp 279 39
all 280
imp 281 39
imp 177 282
imp 161 283
imp 144 284
all 285
all 286
all 287
imp 288 39
imp 137 289
imp 290 39
imp 291 39
imp 110 292
imp 293 39
imp 294 39
all 295
imp 296 39
imp 297 39
all 298
imp 299 39
imp 84 300
= 0 3
+ 32 10
= 303 0
imp 304 39
all 305
imp 306 39
s 140
* 308 9
s 309
= 121 310
imp 311 39
all 312
imp 313 39
* 10 310
+ 315 119
= 6 316
imp 317 39
all 318
imp 319 39
imp 320 39
imp 314 321
imp 322 39
v n14
= 139 324
imp 325 39
all 326
imp 327 39
v n30
* 62 329
v n29
* 111 331
+ 330 332
v n32
* 0 203
* 1 210
+ 335 336
* 334 337
v n31
* 1 203
* 0 210
+ 340 341
* 339 342
+ 338 343
+ 333 344
+ 345 6
* 111 329
* 62 331
+ 347 348
* 339 337
* 334 342
+ 350 351
+ 349 352
+ 353 5
= 346 354
* 62 203
* 111 210
+ 356 357
* 0 329
* 1 331
+ 359 360
+ 358 361
+ 362 10
* 111 203
* 62 210
+ 364 365
* 1 329
* 0 331
+ 367 368
+ 366 369
+ 370 9
= 363 371
imp 372 39
imp 12 373
imp 374 39
imp 375 39
imp 355 376
imp 377 39
imp 378 39
imp 8 379
imp 380 39
imp 381 39
imp 197 382
imp 383 39
imp 384 39
imp 187 385
imp 386 39
imp 387 39
all 388
imp 389 39
imp 390 39
all 391
imp 392 39
imp 393 39
all 394
imp 395 39
imp 396 39
all 397
imp 398 39
imp 399 39
all 400
imp 401 39
imp 402 39
all 403
imp 404 39
imp 405 39
all 406
imp 407 39
imp 408 39
all 409
imp 410 39
imp 177 411
imp 161 412
imp 328 413
all 414
all 415
all 416
imp 417 39
imp 323 418
imp 419 39
imp 420 39
imp 110 421
imp 422 39
imp 423 39
all 424
imp 425 39
imp 426 39
all 427
imp 428 39
= 62 5
= 111 6
= 0 10
= 1 9
imp 433 39
imp 432 434
imp 435 39
imp 436 39
imp 431 437
imp 438 39
imp 439 39
imp 430 440
imp 441 39
imp 429 442
all 443
all 444
all 445
all 446
imp 307 447
imp 302 448
imp 449 39
imp 301 450
imp 451 39
= 51 5
= 49 6
= 62 9
= 111 10
imp 456 39
imp 455 457
imp 458 39
imp 459 39
imp 454 460
imp 461 39
imp 462 39
imp 453 463
imp 464 39
imp 465 39
= 51 6
= 49 5
= 62 10
= 111 9
imp 470 39
imp 469 471
imp 472 39
imp 473 39
imp 468 474
imp 475 39
imp 476 39
imp 467 477
imp 478 39
imp 466 479
imp 480 39
imp 452 481
imp 482 39
imp 483 39
imp 4 484
imp 485 39
imp 486 39
all 487
imp 488 39
imp 489 39
all 490
imp 491 39
imp 492 39
all 493
imp 494 39
imp 495 39
all 496
imp 497 39
imp 498 39
all 499
imp 500 39
imp 501 39
all 502
imp 503 39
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
imp 83 517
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
theorem terminalExact : PellGeneratorGenLinked.target = (.imp Peanlib.PellFullSignedGenerationFormal.fullTarget (.imp PellGeneratorPoszLinked.target (.imp Peanlib.PellGeneratorNegzFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellFullSignedGenerationFormal.fullTarget (.imp PellGeneratorPoszLinked.target (.imp Peanlib.PellGeneratorNegzFormal.fullTarget fullTarget))) := terminalExact ▸ PellGeneratorGenLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellFullSignedGenerationFormal.fullTarget)
    Peanlib.PellFullSignedGenerationFormal.fullPA.2.1 h0 Peanlib.PellFullSignedGenerationFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := PellGeneratorPoszLinked.target)
    PellGeneratorPoszLinked.paProof.2.1 h1 PellGeneratorPoszLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorNegzFormal.fullTarget)
    Peanlib.PellGeneratorNegzFormal.fullPA.2.1 h2 Peanlib.PellGeneratorNegzFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorGenFormal
#print axioms Peanlib.PellGeneratorGenFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorGenFormal.fullDerivation
#print axioms Peanlib.PellGeneratorGenFormal.fullPA
#print axioms Peanlib.PellGeneratorGenFormal.exportedNegative
