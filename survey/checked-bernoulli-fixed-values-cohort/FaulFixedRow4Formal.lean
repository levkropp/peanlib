import Replay
import FaulFixedRow4Linked
import FaulUniformPeelLinked
import FaulFixedRow4Prefix3Formal
import FaulFixedTermValueFormal
import FaulChoosePascalFormal
namespace Peanlib.FaulFixedRow4Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulFixedRow4Linked.target))))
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
+ 28 2
= 87 59
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 59 2
= 94 27
imp 95 8
all 96
imp 97 8
v n8
+ 99 22
= 100 27
+ 25 2
= 102 6
imp 103 8
all 104
imp 105 8
+ 13 1
= 12 107
imp 108 8
all 109
imp 110 8
imp 111 8
imp 106 112
imp 113 8
= 51 27
imp 115 8
all 116
imp 117 8
* 50 22
s 119
= 45 120
imp 121 8
all 122
imp 123 8
* 2 120
+ 125 4
= 52 126
imp 127 8
all 128
imp 129 8
imp 130 8
imp 124 131
imp 132 8
* 50 4
s 134
+ 135 2
s 50
* 137 22
s 138
= 136 139
imp 140 8
all 141
imp 142 8
* 2 139
+ 144 134
= 52 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 143 150
imp 151 8
imp 133 152
imp 118 153
all 154
all 155
+ 69 2
= 157 30
imp 158 8
all 159
imp 160 8
+ 35 59
= 12 162
imp 163 8
all 164
imp 165 8
imp 166 8
imp 161 167
imp 168 8
imp 169 8
imp 156 170
imp 171 8
imp 172 8
imp 114 173
imp 174 8
imp 175 8
all 176
imp 177 8
imp 178 8
all 179
imp 180 8
= 51 70
imp 182 8
all 183
imp 184 8
imp 185 153
all 186
all 187
s 52
+ 189 2
v n11
s 191
* 192 4
s 193
= 190 194
imp 195 8
all 196
imp 197 8
* 2 194
+ 199 52
= 12 200
imp 201 8
all 202
imp 203 8
imp 204 8
imp 198 205
imp 206 8
imp 207 8
imp 188 208
imp 209 8
imp 210 8
imp 114 211
imp 212 8
imp 213 8
all 214
imp 215 8
imp 216 8
all 217
imp 218 8
= 51 99
imp 220 8
all 221
imp 222 8
imp 223 153
all 224
all 225
v n6
s 227
* 228 4
s 229
= 24 230
imp 231 8
all 232
imp 233 8
* 2 230
+ 235 22
= 12 236
imp 237 8
all 238
imp 239 8
imp 240 8
imp 234 241
imp 242 8
imp 243 8
imp 226 244
imp 245 8
imp 246 8
imp 114 247
imp 248 8
imp 249 8
all 250
imp 251 8
imp 252 8
all 253
imp 254 8
* 4 2
* 256 52
= 257 12
imp 258 8
imp 255 259
imp 260 8
imp 261 8
imp 219 262
imp 263 8
imp 264 8
imp 181 265
imp 266 8
imp 267 8
imp 101 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 98 282
imp 283 8
imp 93 284
imp 285 8
= 12 256
imp 287 8
imp 286 288
imp 289 8
imp 290 8
imp 86 291
imp 292 8
imp 293 8
all 294
imp 295 8
imp 296 8
all 297
imp 298 8
+ 12 4
s 300
+ 301 2
s 23
* 303 52
s 304
= 302 305
imp 306 8
all 307
imp 308 8
* 2 305
+ 310 300
= 59 311
imp 312 8
all 313
imp 314 8
imp 315 8
imp 309 316
imp 317 8
imp 318 8
imp 299 319
imp 320 8
imp 321 8
imp 68 322
imp 323 8
imp 324 8
all 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 49 330
all 331
imp 332 8
imp 43 333
imp 334 8
imp 335 8
imp 21 336
imp 337 8
imp 338 8
all 339
imp 340 8
imp 341 8
all 342
imp 343 8
* 1 227
s 345
= 157 346
imp 347 8
all 348
imp 349 8
v n7
* 2 346
+ 352 59
= 351 353
imp 354 8
all 355
imp 356 8
imp 357 8
imp 350 358
imp 359 8
* 25 227
s 361
= 190 362
imp 363 8
all 364
imp 365 8
* 2 362
+ 367 52
= 351 368
imp 369 8
all 370
imp 371 8
imp 372 8
imp 366 373
imp 374 8
* 26 227
s 376
= 24 377
imp 378 8
all 379
imp 380 8
* 2 377
+ 382 22
= 351 383
imp 384 8
all 385
imp 386 8
imp 387 8
imp 381 388
imp 389 8
* 27 227
s 391
= 51 392
imp 393 8
all 394
imp 395 8
* 2 392
+ 397 12
= 351 398
imp 399 8
all 400
imp 401 8
imp 402 8
imp 396 403
imp 404 8
* 1 52
+ 0 406
* 27 22
+ 407 408
s 28
* 410 12
+ 409 411
* 27 4
+ 412 413
= 2 414
imp 405 415
imp 390 416
imp 375 417
imp 360 418
imp 344 419
all 420
all 421
all 422
all 423
all 424
all 425
all 426"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow4Linked.target = (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow4Prefix3Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow4Prefix3Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulFixedRow4Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow4Prefix3Formal.fullTarget)
    Peanlib.FaulFixedRow4Prefix3Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow4Prefix3Formal.fullDerivation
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
end Peanlib.FaulFixedRow4Formal
#print axioms Peanlib.FaulFixedRow4Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow4Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow4Formal.fullPA
#print axioms Peanlib.FaulFixedRow4Formal.exportedNegative
