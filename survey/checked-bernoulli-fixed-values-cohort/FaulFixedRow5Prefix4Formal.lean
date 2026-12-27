import Replay
import FaulFixedRow5Prefix4Linked
import FaulUniformPeelLinked
import FaulFixedRow5Prefix3Formal
import FaulFixedTermValueFormal
import FaulChoosePascalFormal
namespace Peanlib.FaulFixedRow5Prefix4Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulFixedRow5Prefix4Linked.target))))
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
s 1
s 25
s 26
s 27
* 28 4
s 29
= 24 30
imp 31 8
all 32
imp 33 8
* 2 30
+ 35 22
= 12 36
imp 37 8
all 38
imp 39 8
imp 40 8
imp 34 41
imp 42 8
s 4
+ 44 2
= 45 27
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n4
* 23 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n5
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
s 59
v n13
* 69 70
s 71
= 51 72
imp 73 8
all 74
imp 75 8
v n14
* 2 72
+ 78 12
= 77 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 76 84
imp 85 8
s 28
+ 87 2
= 88 59
imp 89 8
all 90
imp 91 8
= 2 0
imp 92 93
+ 59 2
= 95 28
imp 96 8
all 97
imp 98 8
v n8
+ 100 22
= 101 28
+ 25 2
= 103 6
imp 104 8
all 105
imp 106 8
+ 13 1
= 12 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 107 113
imp 114 8
= 51 28
imp 116 8
all 117
imp 118 8
* 50 22
s 120
= 45 121
imp 122 8
all 123
imp 124 8
* 2 121
+ 126 4
= 52 127
imp 128 8
all 129
imp 130 8
imp 131 8
imp 125 132
imp 133 8
* 50 4
s 135
+ 136 2
s 50
* 138 22
s 139
= 137 140
imp 141 8
all 142
imp 143 8
* 2 140
+ 145 135
= 52 146
imp 147 8
all 148
imp 149 8
imp 150 8
imp 144 151
imp 152 8
imp 134 153
imp 119 154
all 155
all 156
+ 69 2
* 87 4
s 159
= 158 160
imp 161 8
all 162
imp 163 8
* 2 160
+ 165 59
= 12 166
imp 167 8
all 168
imp 169 8
imp 170 8
imp 164 171
imp 172 8
imp 173 8
imp 157 174
imp 175 8
imp 176 8
imp 115 177
imp 178 8
imp 179 8
all 180
imp 181 8
imp 182 8
all 183
imp 184 8
= 51 70
imp 186 8
all 187
imp 188 8
imp 189 154
all 190
all 191
s 52
+ 193 2
v n11
s 195
* 196 4
s 197
= 194 198
imp 199 8
all 200
imp 201 8
* 2 198
+ 203 52
= 12 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 202 209
imp 210 8
imp 211 8
imp 192 212
imp 213 8
imp 214 8
imp 115 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
= 51 100
imp 224 8
all 225
imp 226 8
imp 227 154
all 228
all 229
v n6
s 231
* 232 4
s 233
= 24 234
imp 235 8
all 236
imp 237 8
* 2 234
+ 239 22
= 12 240
imp 241 8
all 242
imp 243 8
imp 244 8
imp 238 245
imp 246 8
imp 247 8
imp 230 248
imp 249 8
imp 250 8
imp 115 251
imp 252 8
imp 253 8
all 254
imp 255 8
imp 256 8
all 257
imp 258 8
* 4 2
* 260 52
= 261 12
imp 262 8
imp 259 263
imp 264 8
imp 265 8
imp 223 266
imp 267 8
imp 268 8
imp 185 269
imp 270 8
imp 271 8
imp 102 272
imp 273 8
imp 274 8
all 275
imp 276 8
imp 277 8
all 278
imp 279 8
imp 280 8
all 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 99 286
imp 287 8
imp 94 288
imp 289 8
= 12 260
imp 291 8
imp 290 292
imp 293 8
imp 294 8
imp 86 295
imp 296 8
imp 297 8
all 298
imp 299 8
imp 300 8
all 301
imp 302 8
+ 12 4
s 304
+ 305 2
s 23
* 307 52
s 308
= 306 309
imp 310 8
all 311
imp 312 8
* 2 309
+ 314 304
= 59 315
imp 316 8
all 317
imp 318 8
imp 319 8
imp 313 320
imp 321 8
imp 322 8
imp 303 323
imp 324 8
imp 325 8
imp 68 326
imp 327 8
imp 328 8
all 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 49 334
all 335
imp 336 8
imp 43 337
imp 338 8
imp 339 8
imp 21 340
imp 341 8
imp 342 8
all 343
imp 344 8
imp 345 8
all 346
imp 347 8
* 1 231
s 349
= 158 350
imp 351 8
all 352
imp 353 8
v n7
* 2 350
+ 356 59
= 355 357
imp 358 8
all 359
imp 360 8
imp 361 8
imp 354 362
imp 363 8
* 25 231
s 365
= 194 366
imp 367 8
all 368
imp 369 8
* 2 366
+ 371 52
= 355 372
imp 373 8
all 374
imp 375 8
imp 376 8
imp 370 377
imp 378 8
* 26 231
s 380
= 24 381
imp 382 8
all 383
imp 384 8
* 2 381
+ 386 22
= 355 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 385 392
imp 393 8
* 27 231
s 395
= 51 396
imp 397 8
all 398
imp 399 8
* 2 396
+ 401 12
= 355 402
imp 403 8
all 404
imp 405 8
imp 406 8
imp 400 407
imp 408 8
* 1 52
+ 0 410
* 28 22
+ 411 412
s 87
s 414
s 415
s 416
* 417 12
+ 413 418
* 417 4
+ 419 420
= 2 421
imp 409 422
imp 394 423
imp 379 424
imp 364 425
imp 348 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow5Prefix4Linked.target = (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow5Prefix3Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow5Prefix3Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulFixedRow5Prefix4Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow5Prefix3Formal.fullTarget)
    Peanlib.FaulFixedRow5Prefix3Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow5Prefix3Formal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulFixedTermValueFormal.fullTarget)
    Peanlib.FaulFixedTermValueFormal.fullPA.2.1 h2 Peanlib.FaulFixedTermValueFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.FaulChoosePascalFormal.fullTarget)
    Peanlib.FaulChoosePascalFormal.fullPA.2.1 h3 Peanlib.FaulChoosePascalFormal.fullDerivation
  exact h4
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRow5Prefix4Formal
#print axioms Peanlib.FaulFixedRow5Prefix4Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow5Prefix4Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow5Prefix4Formal.fullPA
#print axioms Peanlib.FaulFixedRow5Prefix4Formal.exportedNegative
