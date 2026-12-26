import Replay
import BernFoldTotalLinked
import BernTermTotalFormal
import BernEmptyLinked
import BernSnocLinked
namespace Peanlib.BernFoldTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (BernFoldTotalLinked.target)))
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
v n3
s 22
+ 23 2
v n4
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
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
s 44
v n11
* 66 67
s 68
= 50 69
imp 70 8
all 71
imp 72 8
v n12
* 2 69
+ 75 12
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
s 1
+ 84 2
= 85 6
imp 86 8
all 87
imp 88 8
+ 13 1
= 12 90
imp 91 8
all 92
imp 93 8
imp 94 8
imp 89 95
imp 96 8
v n18
= 50 98
imp 99 8
all 100
imp 101 8
* 49 22
s 103
= 43 104
imp 105 8
all 106
imp 107 8
* 2 104
+ 109 4
= 25 110
imp 111 8
all 112
imp 113 8
imp 114 8
imp 108 115
imp 116 8
* 49 4
s 118
+ 119 2
s 49
* 121 22
s 122
= 120 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 118
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
imp 117 136
imp 102 137
all 138
all 139
v n6
s 141
+ 142 2
v n16
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 141
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 140 161
imp 162 8
imp 163 8
imp 97 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
v n13
s 173
= 50 174
imp 175 8
all 176
imp 177 8
imp 178 137
all 179
all 180
+ 66 2
s 67
s 183
* 184 4
s 185
= 182 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 44
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
imp 199 8
imp 181 200
imp 201 8
imp 202 8
imp 97 203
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
= 3 22
imp 215 8
all 216
imp 217 8
= 43 25
imp 219 8
all 220
imp 221 8
* 22 12
+ 223 2
= 224 25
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
v n14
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
+ 74 22
v n17
s 253
= 252 254
v n22
s 256
= 50 257
imp 258 8
all 259
imp 260 8
imp 261 137
all 262
all 263
v n20
s 265
s 266
* 267 4
s 268
= 182 269
imp 270 8
all 271
imp 272 8
* 2 269
+ 274 44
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
imp 97 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
= 50 253
imp 295 8
all 296
imp 297 8
imp 298 137
all 299
all 300
+ 26 2
v n15
s 303
* 304 4
s 305
= 302 306
imp 307 8
all 308
imp 309 8
* 2 306
+ 311 25
= 12 312
imp 313 8
all 314
imp 315 8
imp 316 8
imp 310 317
imp 318 8
imp 319 8
imp 301 320
imp 321 8
imp 322 8
imp 97 323
imp 324 8
imp 325 8
all 326
imp 327 8
imp 328 8
all 329
imp 330 8
v n8
= 50 332
imp 333 8
all 334
imp 335 8
imp 336 137
all 337
all 338
* 142 4
s 340
= 24 341
imp 342 8
all 343
imp 344 8
* 2 341
+ 346 22
= 12 347
imp 348 8
all 349
imp 350 8
imp 351 8
imp 345 352
imp 353 8
imp 354 8
imp 339 355
imp 356 8
imp 357 8
imp 97 358
imp 359 8
imp 360 8
all 361
imp 362 8
imp 363 8
all 364
imp 365 8
* 4 2
* 367 25
= 368 12
imp 369 8
imp 366 370
imp 371 8
imp 372 8
imp 331 373
imp 374 8
imp 375 8
imp 294 376
imp 377 8
imp 378 8
imp 255 379
imp 380 8
imp 381 8
all 382
imp 383 8
imp 384 8
all 385
imp 386 8
imp 387 8
all 388
imp 389 8
imp 390 8
all 391
imp 392 8
imp 251 393
imp 394 8
imp 246 395
imp 396 8
= 25 367
imp 398 8
imp 397 399
imp 400 8
imp 401 8
imp 235 402
imp 403 8
imp 404 8
imp 211 405
imp 406 8
imp 407 8
imp 172 408
imp 409 8
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
all 417
imp 418 8
imp 419 8
all 420
imp 421 8
* 2 4
= 12 423
imp 424 8
imp 422 425
imp 426 8
imp 427 8
imp 83 428
imp 429 8
imp 430 8
all 431
imp 432 8
imp 433 8
all 434
imp 435 8
+ 12 4
s 437
+ 438 2
s 23
* 440 25
s 441
= 439 442
imp 443 8
all 444
imp 445 8
* 2 442
+ 447 437
= 44 448
imp 449 8
all 450
imp 451 8
imp 452 8
imp 446 453
imp 454 8
imp 455 8
imp 436 456
imp 457 8
imp 458 8
imp 65 459
imp 460 8
imp 461 8
all 462
imp 463 8
imp 464 8
all 465
imp 466 8
imp 48 467
all 468
imp 469 8
imp 41 470
imp 471 8
imp 472 8
imp 21 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
all 484
all 485
all 486
all 487"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : BernFoldTotalLinked.target = (.imp Peanlib.BernTermTotalFormal.fullTarget (.imp BernEmptyLinked.target (.imp BernSnocLinked.target fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.BernTermTotalFormal.fullTarget (.imp BernEmptyLinked.target (.imp BernSnocLinked.target fullTarget))) := terminalExact ▸ BernFoldTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.BernTermTotalFormal.fullTarget)
    Peanlib.BernTermTotalFormal.fullPA.2.1 h0 Peanlib.BernTermTotalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := BernEmptyLinked.target)
    BernEmptyLinked.paProof.2.1 h1 BernEmptyLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := BernSnocLinked.target)
    BernSnocLinked.paProof.2.1 h2 BernSnocLinked.paProof.2.2
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.BernFoldTotalFormal
#print axioms Peanlib.BernFoldTotalFormal.fullTargetExact
#print axioms Peanlib.BernFoldTotalFormal.fullDerivation
#print axioms Peanlib.BernFoldTotalFormal.fullPA
#print axioms Peanlib.BernFoldTotalFormal.exportedNegative
