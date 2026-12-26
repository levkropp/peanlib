import Replay
import PellGeneratorZboundLinked
import PellGeneratorPowerFormal
import PellPowerGraphFormal
namespace Peanlib.PellGeneratorZboundFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellGeneratorZboundLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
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
v n5
v n4
* 50 51
= 52 3
= 51 3
+ 32 3
* 55 55
+ 56 32
+ 3 3
* 58 58
+ 59 3
+ 57 60
* 61 61
+ 62 57
s 63
+ 64 37
v n1
* 32 66
s 67
= 65 68
imp 69 40
all 70
imp 71 40
v n2
* 37 68
+ 74 63
= 73 75
imp 76 40
all 77
imp 78 40
imp 79 40
imp 72 80
imp 81 40
+ 10 50
* 83 83
+ 84 10
v n3
+ 51 86
* 87 87
+ 88 51
+ 85 89
* 90 90
+ 91 85
s 92
+ 93 37
s 6
* 95 66
s 96
= 94 97
imp 98 40
all 99
imp 100 40
* 37 97
+ 102 92
= 73 103
imp 104 40
all 105
imp 106 40
imp 107 40
imp 101 108
imp 109 40
s 86
+ 111 37
= 112 0
imp 113 40
all 114
imp 115 40
s 73
+ 117 37
* 111 51
s 119
= 118 120
imp 121 40
all 122
imp 123 40
* 37 120
+ 125 73
= 50 126
imp 127 40
all 128
imp 129 40
imp 130 40
imp 124 131
imp 132 40
s 66
+ 134 37
s 111
* 136 51
s 137
= 135 138
imp 139 40
all 140
imp 141 40
* 37 138
+ 143 66
= 50 144
imp 145 40
all 146
imp 147 40
imp 148 40
imp 142 149
imp 150 40
+ 9 10
* 152 152
+ 153 9
+ 50 51
* 155 155
+ 156 50
+ 154 157
* 158 158
+ 159 154
= 5 160
+ 86 73
* 162 162
+ 163 86
+ 66 37
* 165 165
+ 166 66
+ 164 167
* 168 168
+ 169 164
= 6 170
* 86 73
= 172 3
v n22
* 9 174
v n21
* 10 176
+ 175 177
v n24
v n20
* 50 180
v n19
* 51 182
+ 181 183
* 179 184
v n23
* 51 180
* 50 182
+ 187 188
* 186 189
+ 185 190
+ 178 191
+ 192 73
* 10 174
* 9 176
+ 194 195
* 186 184
* 179 189
+ 197 198
+ 196 199
+ 200 86
= 193 201
* 66 37
= 203 3
* 9 180
* 10 182
+ 205 206
* 50 174
* 51 176
+ 208 209
+ 207 210
+ 211 37
* 10 180
* 9 182
+ 213 214
* 51 174
* 50 176
+ 216 217
+ 215 218
+ 219 66
= 212 220
imp 221 40
imp 204 222
imp 223 40
imp 224 40
imp 202 225
imp 226 40
imp 227 40
imp 173 228
imp 229 40
imp 230 40
imp 171 231
imp 232 40
imp 233 40
imp 161 234
imp 235 40
imp 236 40
all 237
imp 238 40
imp 239 40
all 240
imp 241 40
imp 242 40
all 243
imp 244 40
imp 245 40
all 246
imp 247 40
imp 248 40
all 249
imp 250 40
imp 251 40
all 252
imp 253 40
imp 254 40
all 255
imp 256 40
imp 257 40
all 258
imp 259 40
imp 151 260
imp 133 261
imp 116 262
all 263
all 264
all 265
imp 266 40
imp 110 267
imp 268 40
imp 269 40
imp 82 270
imp 271 40
imp 272 40
all 273
imp 274 40
imp 275 40
all 276
imp 277 40
imp 54 278
= 50 3
+ 32 37
= 281 50
imp 282 40
all 283
imp 284 40
s 0
* 286 66
s 287
= 94 288
imp 289 40
all 290
imp 291 40
* 37 288
+ 293 92
= 73 294
imp 295 40
all 296
imp 297 40
imp 298 40
imp 292 299
imp 300 40
v n14
= 112 302
imp 303 40
all 304
imp 305 40
v n26
* 9 307
v n25
* 10 309
+ 308 310
v n28
* 50 179
* 51 186
+ 313 314
* 312 315
v n27
* 51 179
* 50 186
+ 318 319
* 317 320
+ 316 321
+ 311 322
+ 323 73
* 10 307
* 9 309
+ 325 326
* 317 315
* 312 320
+ 328 329
+ 327 330
+ 331 86
= 324 332
* 9 179
* 10 186
+ 334 335
* 50 307
* 51 309
+ 337 338
+ 336 339
+ 340 37
* 10 179
* 9 186
+ 342 343
* 51 307
* 50 309
+ 345 346
+ 344 347
+ 348 66
= 341 349
imp 350 40
imp 204 351
imp 352 40
imp 353 40
imp 333 354
imp 355 40
imp 356 40
imp 173 357
imp 358 40
imp 359 40
imp 171 360
imp 361 40
imp 362 40
imp 161 363
imp 364 40
imp 365 40
all 366
imp 367 40
imp 368 40
all 369
imp 370 40
imp 371 40
all 372
imp 373 40
imp 374 40
all 375
imp 376 40
imp 377 40
all 378
imp 379 40
imp 380 40
all 381
imp 382 40
imp 383 40
all 384
imp 385 40
imp 386 40
all 387
imp 388 40
imp 151 389
imp 133 390
imp 306 391
all 392
all 393
all 394
imp 395 40
imp 301 396
imp 397 40
imp 398 40
imp 82 399
imp 400 40
imp 401 40
all 402
imp 403 40
imp 404 40
all 405
imp 406 40
= 9 86
= 10 73
= 50 37
= 51 66
imp 411 40
imp 410 412
imp 413 40
imp 414 40
imp 409 415
imp 416 40
imp 417 40
imp 408 418
imp 419 40
imp 407 420
all 421
all 422
all 423
all 424
imp 285 425
imp 280 426
imp 427 40
imp 279 428
imp 429 40
+ 32 86
s 431
+ 432 37
= 433 51
imp 434 40
all 435
imp 436 40
+ 1 5
+ 438 37
= 439 87
imp 440 40
all 441
imp 442 40
imp 437 443
imp 430 444
imp 53 445
imp 49 446
imp 43 447
imp 34 448
imp 12 449
imp 8 450
imp 4 451
all 452
all 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
all 462
all 463"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellGeneratorZboundLinked.target = (.imp Peanlib.PellGeneratorPowerFormal.fullTarget (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellGeneratorPowerFormal.fullTarget (.imp Peanlib.PellPowerGraphFormal.fullTarget fullTarget)) := terminalExact ▸ PellGeneratorZboundLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellGeneratorPowerFormal.fullTarget)
    Peanlib.PellGeneratorPowerFormal.fullPA.2.1 h0 Peanlib.PellGeneratorPowerFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellPowerGraphFormal.fullTarget)
    Peanlib.PellPowerGraphFormal.fullPA.2.1 h1 Peanlib.PellPowerGraphFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellGeneratorZboundFormal
#print axioms Peanlib.PellGeneratorZboundFormal.fullTargetExact
#print axioms Peanlib.PellGeneratorZboundFormal.fullDerivation
#print axioms Peanlib.PellGeneratorZboundFormal.fullPA
#print axioms Peanlib.PellGeneratorZboundFormal.exportedNegative
