import Replay
import FaulAlternatingBinomialZeroLinked
import FaulEvenPrefixPascalFormal
import FaulOddPrefixPascalFormal
namespace Peanlib.FaulAlternatingBinomialZeroFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulAlternatingBinomialZeroLinked.target))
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
v n6
s 46
s 47
= 45 48
imp 49 8
all 50
imp 51 8
s 12
+ 53 2
v n3
s 55
* 56 22
s 57
= 54 58
imp 59 8
all 60
imp 61 8
* 2 58
+ 63 12
= 25 64
imp 65 8
all 66
imp 67 8
imp 68 8
imp 62 69
imp 70 8
v n9
s 72
s 73
+ 74 2
= 75 22
imp 76 8
all 77
imp 78 8
= 2 0
imp 79 80
+ 22 2
= 82 73
imp 83 8
all 84
imp 85 8
v n7
+ 87 55
v n12
s 89
= 88 90
s 1
+ 92 2
= 93 6
imp 94 8
all 95
imp 96 8
+ 13 1
= 12 98
imp 99 8
all 100
imp 101 8
imp 102 8
imp 97 103
imp 104 8
v n17
s 106
= 54 107
imp 108 8
all 109
imp 110 8
* 53 55
s 112
= 45 113
imp 114 8
all 115
imp 116 8
* 2 113
+ 118 4
= 22 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
* 53 4
s 127
+ 128 2
s 53
* 130 55
s 131
= 129 132
imp 133 8
all 134
imp 135 8
* 2 132
+ 137 127
= 22 138
imp 139 8
all 140
imp 141 8
imp 142 8
imp 136 143
imp 144 8
imp 126 145
imp 111 146
all 147
all 148
+ 26 2
v n15
s 151
s 152
* 153 4
s 154
= 150 155
imp 156 8
all 157
imp 158 8
* 2 155
+ 160 25
= 12 161
imp 162 8
all 163
imp 164 8
imp 165 8
imp 159 166
imp 167 8
imp 168 8
imp 149 169
imp 170 8
imp 171 8
imp 105 172
imp 173 8
imp 174 8
all 175
imp 176 8
imp 177 8
all 178
imp 179 8
= 54 89
imp 181 8
all 182
imp 183 8
imp 184 146
all 185
all 186
v n10
s 188
* 189 4
s 190
= 24 191
imp 192 8
all 193
imp 194 8
* 2 191
+ 196 22
= 12 197
imp 198 8
all 199
imp 200 8
imp 201 8
imp 195 202
imp 203 8
imp 204 8
imp 187 205
imp 206 8
imp 207 8
imp 105 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
v n8
= 54 217
imp 218 8
all 219
imp 220 8
imp 221 146
all 222
all 223
+ 56 2
* 47 4
s 226
= 225 227
imp 228 8
all 229
imp 230 8
* 2 227
+ 232 55
= 12 233
imp 234 8
all 235
imp 236 8
imp 237 8
imp 231 238
imp 239 8
imp 240 8
imp 224 241
imp 242 8
imp 243 8
imp 105 244
imp 245 8
imp 246 8
all 247
imp 248 8
imp 249 8
all 250
imp 251 8
* 4 2
* 253 22
= 254 12
imp 255 8
imp 252 256
imp 257 8
imp 258 8
imp 216 259
imp 260 8
imp 261 8
imp 180 262
imp 263 8
imp 264 8
imp 91 265
imp 266 8
imp 267 8
all 268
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
imp 86 279
imp 280 8
imp 81 281
imp 282 8
+ 2 2
= 22 284
imp 285 8
all 286
imp 287 8
= 4 2
imp 288 289
imp 288 8
= 4 0
imp 291 292
imp 293 8
imp 290 294
imp 295 8
imp 296 8
imp 283 297
imp 298 8
imp 299 8
all 300
imp 301 8
+ 12 4
s 303
+ 304 2
s 56
* 306 22
s 307
= 305 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 303
= 25 314
imp 315 8
all 316
imp 317 8
imp 318 8
imp 312 319
imp 320 8
imp 321 8
imp 302 322
imp 323 8
imp 324 8
imp 71 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 52 333
all 334
imp 335 8
imp 43 336
imp 337 8
imp 338 8
imp 21 339
imp 340 8
imp 341 8
all 342
imp 343 8
imp 344 8
all 345
imp 346 8
= 225 30
imp 348 8
all 349
imp 350 8
+ 35 55
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 351 357
imp 358 8
imp 291 289
imp 288 292
imp 361 8
imp 360 362
imp 363 8
imp 364 8
imp 283 365
imp 366 8
imp 367 8
all 368
imp 369 8
imp 370 322
imp 371 8
imp 372 8
imp 71 373
imp 374 8
imp 375 8
all 376
imp 377 8
imp 378 8
all 379
imp 380 8
imp 52 381
all 382
imp 383 8
imp 359 384
imp 385 8
imp 386 8
imp 21 387
imp 388 8
imp 389 8
all 390
imp 391 8
imp 392 8
all 393
imp 394 8
imp 395 289
imp 347 396
all 397
all 398
all 399"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulAlternatingBinomialZeroLinked.target = (.imp Peanlib.FaulEvenPrefixPascalFormal.fullTarget (.imp Peanlib.FaulOddPrefixPascalFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulEvenPrefixPascalFormal.fullTarget (.imp Peanlib.FaulOddPrefixPascalFormal.fullTarget fullTarget)) := terminalExact ▸ FaulAlternatingBinomialZeroLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulEvenPrefixPascalFormal.fullTarget)
    Peanlib.FaulEvenPrefixPascalFormal.fullPA.2.1 h0 Peanlib.FaulEvenPrefixPascalFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulOddPrefixPascalFormal.fullTarget)
    Peanlib.FaulOddPrefixPascalFormal.fullPA.2.1 h1 Peanlib.FaulOddPrefixPascalFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulAlternatingBinomialZeroFormal
#print axioms Peanlib.FaulAlternatingBinomialZeroFormal.fullTargetExact
#print axioms Peanlib.FaulAlternatingBinomialZeroFormal.fullDerivation
#print axioms Peanlib.FaulAlternatingBinomialZeroFormal.fullPA
#print axioms Peanlib.FaulAlternatingBinomialZeroFormal.exportedNegative
