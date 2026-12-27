import Replay
import FaulSpecCoefficientsLinked
import BernAdjacentLinked
import FaulNatChooseSymmOfEqAddLinked
namespace Peanlib.FaulSpecCoefficientsFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulSpecCoefficientsLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
+ 9 1
v n6
= 10 11
imp 12 5
all 13
imp 14 5
v n4
v n3
+ 16 17
= 18 9
imp 15 19
+ 11 1
= 21 9
imp 22 5
all 23
imp 24 5
z
= 17 26
imp 25 27
imp 28 5
imp 20 29
imp 30 5
s 11
+ 32 1
= 33 9
imp 34 5
all 35
imp 36 5
= 3 26
imp 37 38
v n8
+ 40 17
v n9
= 41 42
s 26
s 44
+ 45 1
* 44 0
s 47
= 46 48
imp 49 5
all 50
imp 51 5
* 1 48
+ 53 44
= 3 54
imp 55 5
all 56
imp 57 5
imp 58 5
imp 52 59
imp 60 5
s 3
+ 62 1
v n14
= 63 64
imp 65 5
all 66
imp 67 5
s 0
+ 69 1
* 62 17
s 71
= 70 72
imp 73 5
all 74
imp 75 5
* 1 72
+ 77 0
= 16 78
imp 79 5
all 80
imp 81 5
imp 82 5
imp 76 83
imp 84 5
* 62 0
s 86
+ 87 1
s 62
* 89 17
s 90
= 88 91
imp 92 5
all 93
imp 94 5
* 1 91
+ 96 86
= 16 97
imp 98 5
all 99
imp 100 5
imp 101 5
imp 95 102
imp 103 5
imp 85 104
imp 68 105
all 106
all 107
s 9
+ 109 1
v n12
s 111
* 112 0
s 113
= 110 114
imp 115 5
all 116
imp 117 5
* 1 114
+ 119 9
= 3 120
imp 121 5
all 122
imp 123 5
imp 124 5
imp 118 125
imp 126 5
imp 127 5
imp 108 128
imp 129 5
imp 130 5
imp 61 131
imp 132 5
imp 133 5
all 134
imp 135 5
imp 136 5
all 137
imp 138 5
v n13
= 63 140
imp 141 5
all 142
imp 143 5
imp 144 105
all 145
all 146
s 16
+ 148 1
v n11
s 150
* 151 0
s 152
= 149 153
imp 154 5
all 155
imp 156 5
* 1 153
+ 158 16
= 3 159
imp 160 5
all 161
imp 162 5
imp 163 5
imp 157 164
imp 165 5
imp 166 5
imp 147 167
imp 168 5
imp 169 5
imp 61 170
imp 171 5
imp 172 5
all 173
imp 174 5
imp 175 5
all 176
imp 177 5
= 63 40
imp 179 5
all 180
imp 181 5
imp 182 105
all 183
all 184
s 17
+ 186 1
* 32 0
s 188
= 187 189
imp 190 5
all 191
imp 192 5
* 1 189
+ 194 17
= 3 195
imp 196 5
all 197
imp 198 5
imp 199 5
imp 193 200
imp 201 5
imp 202 5
imp 185 203
imp 204 5
imp 205 5
imp 61 206
imp 207 5
imp 208 5
all 209
imp 210 5
imp 211 5
all 212
imp 213 5
* 0 1
* 215 11
= 216 3
imp 217 5
imp 214 218
imp 219 5
imp 220 5
imp 178 221
imp 222 5
imp 223 5
imp 139 224
imp 225 5
imp 226 5
imp 43 227
imp 228 5
imp 229 5
all 230
imp 231 5
imp 232 5
all 233
imp 234 5
imp 235 5
all 236
imp 237 5
imp 238 5
all 239
imp 240 5
imp 15 241
imp 242 5
imp 39 243
imp 244 5
= 33 16
imp 246 5
all 247
imp 248 5
= 0 26
imp 249 250
+ 16 1
= 252 11
imp 253 5
all 254
imp 255 5
v n7
+ 257 17
= 258 42
= 63 111
imp 260 5
all 261
imp 262 5
imp 263 105
all 264
all 265
v n10
s 267
* 268 0
s 269
= 149 270
imp 271 5
all 272
imp 273 5
* 1 270
+ 275 16
= 3 276
imp 277 5
all 278
imp 279 5
imp 280 5
imp 274 281
imp 282 5
imp 283 5
imp 266 284
imp 285 5
imp 286 5
imp 61 287
imp 288 5
imp 289 5
all 290
imp 291 5
imp 292 5
all 293
imp 294 5
* 215 9
= 296 3
imp 297 5
imp 214 298
imp 299 5
imp 300 5
imp 295 301
imp 302 5
imp 303 5
imp 139 304
imp 305 5
imp 306 5
imp 259 307
imp 308 5
imp 309 5
all 310
imp 311 5
imp 312 5
all 313
imp 314 5
imp 315 5
all 316
imp 317 5
imp 318 5
all 319
imp 320 5
imp 256 321
imp 322 5
imp 251 323
imp 324 5
s 32
+ 326 1
= 327 9
imp 328 5
all 329
imp 330 5
= 1 26
imp 331 332
= 10 32
imp 334 5
all 335
imp 336 5
s 42
= 41 338
s 64
= 63 340
imp 341 5
all 342
imp 343 5
imp 344 105
all 345
all 346
s 112
* 348 0
s 349
= 110 350
imp 351 5
all 352
imp 353 5
* 1 350
+ 355 9
= 3 356
imp 357 5
all 358
imp 359 5
imp 360 5
imp 354 361
imp 362 5
imp 363 5
imp 347 364
imp 365 5
imp 366 5
imp 61 367
imp 368 5
imp 369 5
all 370
imp 371 5
imp 372 5
all 373
imp 374 5
* 215 16
= 376 3
imp 377 5
imp 214 378
imp 379 5
imp 380 5
imp 178 381
imp 382 5
imp 383 5
imp 375 384
imp 385 5
imp 386 5
imp 339 387
imp 388 5
imp 389 5
all 390
imp 391 5
imp 392 5
all 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 337 401
imp 402 5
imp 333 403
imp 404 5
* 186 1
* 109 0
= 406 407
imp 408 5
imp 405 409
imp 410 5
imp 411 5
imp 325 412
imp 413 5
imp 414 5
imp 245 415
imp 416 5
imp 417 5
imp 31 418
imp 419 5
imp 420 5
all 421
imp 422 5
imp 423 5
all 424
imp 425 5
imp 426 5
all 427
imp 428 5
imp 429 5
all 430
imp 431 5
imp 8 432
all 433
all 434"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulSpecCoefficientsLinked.target = (.imp BernAdjacentLinked.target (.imp FaulNatChooseSymmOfEqAddLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp BernAdjacentLinked.target (.imp FaulNatChooseSymmOfEqAddLinked.target fullTarget)) := terminalExact ▸ FaulSpecCoefficientsLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := BernAdjacentLinked.target)
    BernAdjacentLinked.paProof.2.1 h0 BernAdjacentLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulNatChooseSymmOfEqAddLinked.target)
    FaulNatChooseSymmOfEqAddLinked.paProof.2.1 h1 FaulNatChooseSymmOfEqAddLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulSpecCoefficientsFormal
#print axioms Peanlib.FaulSpecCoefficientsFormal.fullTargetExact
#print axioms Peanlib.FaulSpecCoefficientsFormal.fullDerivation
#print axioms Peanlib.FaulSpecCoefficientsFormal.fullPA
#print axioms Peanlib.FaulSpecCoefficientsFormal.exportedNegative
