import Replay
import FaulFixedTermValueLinked
import FaulChooseUniqueLinked
namespace Peanlib.FaulFixedTermValueFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulFixedTermValueLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n6
s 4
v n8
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n9
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n7
s 24
+ 25 2
= 26 4
imp 27 10
all 28
imp 29 10
z
= 2 31
imp 30 32
+ 4 2
= 34 24
imp 35 10
all 36
imp 37 10
v n3
+ 14 39
v n10
= 40 41
s 31
s 43
+ 44 2
v n1
* 43 46
s 47
= 45 48
imp 49 10
all 50
imp 51 10
* 2 48
+ 53 43
= 0 54
imp 55 10
all 56
imp 57 10
imp 58 10
imp 52 59
imp 60 10
v n15
= 3 62
imp 63 10
all 64
imp 65 10
s 46
+ 67 2
* 1 39
s 69
= 68 70
imp 71 10
all 72
imp 73 10
v n4
* 2 70
+ 76 46
= 75 77
imp 78 10
all 79
imp 80 10
imp 81 10
imp 74 82
imp 83 10
* 1 46
s 85
+ 86 2
s 1
* 88 39
s 89
= 87 90
imp 91 10
all 92
imp 93 10
* 2 90
+ 95 85
= 75 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 94 101
imp 102 10
imp 84 103
imp 66 104
all 105
all 106
v n5
s 108
+ 109 2
v n13
s 111
* 112 46
s 113
= 110 114
imp 115 10
all 116
imp 117 10
* 2 114
+ 119 108
= 0 120
imp 121 10
all 122
imp 123 10
imp 124 10
imp 118 125
imp 126 10
imp 127 10
imp 107 128
imp 129 10
imp 130 10
imp 61 131
imp 132 10
imp 133 10
all 134
imp 135 10
imp 136 10
all 137
imp 138 10
v n14
= 3 140
imp 141 10
all 142
imp 143 10
imp 144 104
all 145
all 146
s 75
+ 148 2
v n12
s 150
* 151 46
s 152
= 149 153
imp 154 10
all 155
imp 156 10
* 2 153
+ 158 75
= 0 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 157 164
imp 165 10
imp 166 10
imp 147 167
imp 168 10
imp 169 10
imp 61 170
imp 171 10
imp 172 10
all 173
imp 174 10
imp 175 10
all 176
imp 177 10
= 3 6
imp 179 10
all 180
imp 181 10
imp 182 104
all 183
all 184
s 39
+ 186 2
* 5 46
s 188
= 187 189
imp 190 10
all 191
imp 192 10
* 2 189
+ 194 39
= 0 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 193 200
imp 201 10
imp 202 10
imp 185 203
imp 204 10
imp 205 10
imp 61 206
imp 207 10
imp 208 10
all 209
imp 210 10
imp 211 10
all 212
imp 213 10
* 46 2
* 215 75
= 216 0
imp 217 10
imp 214 218
imp 219 10
imp 220 10
imp 178 221
imp 222 10
imp 223 10
imp 139 224
imp 225 10
imp 226 10
imp 42 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 232 10
all 233
imp 234 10
imp 235 10
all 236
imp 237 10
imp 238 10
all 239
imp 240 10
imp 38 241
imp 242 10
imp 33 243
imp 244 10
= 75 215
imp 246 10
imp 245 247
imp 248 10
imp 249 10
imp 23 250
imp 251 10
imp 252 10
all 253
imp 254 10
imp 255 10
all 256
imp 257 10
* 148 4
s 259
= 3 260
imp 261 10
all 262
imp 263 10
* 2 260
+ 265 0
= 24 266
imp 267 10
all 268
imp 269 10
imp 270 10
imp 264 271
imp 272 10
= 110 75
imp 274 10
all 275
imp 276 10
imp 277 32
+ 75 2
= 279 108
imp 280 10
all 281
imp 282 10
+ 24 39
= 284 6
= 3 111
imp 286 10
all 287
imp 288 10
imp 289 104
all 290
all 291
v n11
s 293
* 294 46
s 295
= 110 296
imp 297 10
all 298
imp 299 10
* 2 296
+ 301 108
= 0 302
imp 303 10
all 304
imp 305 10
imp 306 10
imp 300 307
imp 308 10
imp 309 10
imp 292 310
imp 311 10
imp 312 10
imp 61 313
imp 314 10
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
= 3 150
imp 322 10
all 323
imp 324 10
imp 325 104
all 326
all 327
s 41
* 329 46
s 330
= 149 331
imp 332 10
all 333
imp 334 10
* 2 331
+ 336 75
= 0 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 335 342
imp 343 10
imp 344 10
imp 328 345
imp 346 10
imp 347 10
imp 61 348
imp 349 10
imp 350 10
all 351
imp 352 10
imp 353 10
all 354
imp 355 10
imp 356 221
imp 357 10
imp 358 10
imp 321 359
imp 360 10
imp 361 10
imp 285 362
imp 363 10
imp 364 10
all 365
imp 366 10
imp 367 10
all 368
imp 369 10
imp 370 10
all 371
imp 372 10
imp 373 10
all 374
imp 375 10
imp 283 376
imp 377 10
imp 278 378
imp 379 10
* 2 46
= 0 381
imp 380 382
imp 273 383
imp 258 384
all 385
all 386
all 387
all 388
all 389
all 390
all 391"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedTermValueLinked.target = (.imp FaulChooseUniqueLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulChooseUniqueLinked.target fullTarget) := terminalExact ▸ FaulFixedTermValueLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulChooseUniqueLinked.target)
    FaulChooseUniqueLinked.paProof.2.1 h0 FaulChooseUniqueLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedTermValueFormal
#print axioms Peanlib.FaulFixedTermValueFormal.fullTargetExact
#print axioms Peanlib.FaulFixedTermValueFormal.fullDerivation
#print axioms Peanlib.FaulFixedTermValueFormal.fullPA
#print axioms Peanlib.FaulFixedTermValueFormal.exportedNegative
