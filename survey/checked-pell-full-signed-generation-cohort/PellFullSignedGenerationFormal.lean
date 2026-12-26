import Replay
import PellFullSignedGenerationLinked
import PellFundGenerationFormal
import PellPositiveVariantReplay
namespace Peanlib.PellFullSignedGenerationFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellFullSignedGenerationLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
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
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
+ 54 37
+ 9 10
= 120 121
imp 122 40
all 123
imp 124 40
+ 32 3
* 126 126
+ 127 32
+ 3 3
* 129 129
+ 130 3
+ 128 131
* 132 132
+ 133 128
s 134
+ 135 37
* 32 54
s 137
= 136 138
imp 139 40
all 140
imp 141 40
* 37 138
+ 143 134
= 51 144
imp 145 40
all 146
imp 147 40
imp 148 40
imp 142 149
imp 150 40
+ 5 6
+ 152 3
* 153 153
+ 154 152
+ 121 3
* 156 156
+ 157 121
+ 155 158
* 159 159
+ 160 155
s 161
+ 162 37
s 50
* 164 54
s 165
= 163 166
imp 167 40
all 168
imp 169 40
* 37 166
+ 171 161
= 51 172
imp 173 40
all 174
imp 175 40
imp 176 40
imp 170 177
imp 178 40
+ 164 37
= 180 6
imp 181 40
all 182
imp 183 40
s 51
+ 185 37
* 164 10
s 187
= 186 188
imp 189 40
all 190
imp 191 40
* 37 188
+ 193 51
= 9 194
imp 195 40
all 196
imp 197 40
imp 198 40
imp 192 199
imp 200 40
s 54
+ 202 37
s 164
* 204 10
s 205
= 203 206
imp 207 40
all 208
imp 209 40
* 37 206
+ 211 54
= 9 212
imp 213 40
all 214
imp 215 40
imp 216 40
imp 210 217
imp 218 40
* 152 152
+ 220 5
* 121 121
+ 222 9
+ 221 223
* 224 224
+ 225 221
= 0 226
+ 50 51
* 228 228
+ 229 50
* 120 120
+ 231 54
+ 230 232
* 233 233
+ 234 230
= 1 235
v n21
* 5 237
v n20
* 6 239
+ 238 240
v n23
v n19
* 9 243
v n18
* 10 245
+ 244 246
* 242 247
v n22
* 10 243
* 9 245
+ 250 251
* 249 252
+ 248 253
+ 241 254
+ 255 51
* 6 237
* 5 239
+ 257 258
* 249 247
* 242 252
+ 260 261
+ 259 262
+ 263 50
= 256 264
* 5 243
* 6 245
+ 266 267
* 9 237
* 10 239
+ 269 270
+ 268 271
+ 272 37
* 6 243
* 5 245
+ 274 275
* 10 237
* 9 239
+ 277 278
+ 276 279
+ 280 54
= 273 281
imp 282 40
imp 56 283
imp 284 40
imp 285 40
imp 265 286
imp 287 40
imp 288 40
imp 53 289
imp 290 40
imp 291 40
imp 236 292
imp 293 40
imp 294 40
imp 227 295
imp 296 40
imp 297 40
all 298
imp 299 40
imp 300 40
all 301
imp 302 40
imp 303 40
all 304
imp 305 40
imp 306 40
all 307
imp 308 40
imp 309 40
all 310
imp 311 40
imp 312 40
all 313
imp 314 40
imp 315 40
all 316
imp 317 40
imp 318 40
all 319
imp 320 40
imp 219 321
imp 201 322
imp 184 323
all 324
all 325
all 326
imp 327 40
imp 179 328
imp 329 40
imp 330 40
imp 151 331
imp 332 40
imp 333 40
all 334
imp 335 40
imp 336 40
all 337
imp 338 40
= 10 90
= 50 3
+ 51 54
= 51 342
= 54 3
imp 344 40
imp 343 345
imp 346 40
imp 347 40
imp 341 348
imp 349 40
imp 350 40
imp 340 351
imp 352 40
imp 353 40
= 51 3
= 54 342
imp 356 40
imp 355 357
imp 358 40
imp 359 40
imp 341 360
imp 361 40
imp 362 40
imp 340 363
imp 364 40
imp 365 40
= 10 3
= 50 90
imp 368 360
imp 369 40
imp 370 40
imp 367 371
imp 372 40
imp 373 40
imp 368 348
imp 375 40
imp 376 40
imp 367 377
imp 378 40
imp 374 379
imp 366 380
imp 354 381
imp 382 40
imp 339 383
imp 384 40
imp 385 40
imp 125 386
imp 387 40
imp 388 40
all 389
imp 390 40
imp 119 391
imp 56 392
imp 53 393
imp 108 394
imp 34 395
imp 12 396
imp 8 397
imp 4 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFullSignedGenerationLinked.target = (.imp Peanlib.PellFundGenerationFormal.fullTarget (.imp PellPositiveVariantReplay.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellFundGenerationFormal.fullTarget (.imp PellPositiveVariantReplay.target fullTarget)) := terminalExact ▸ PellFullSignedGenerationLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellFundGenerationFormal.fullTarget)
    Peanlib.PellFundGenerationFormal.fullPA.2.1 h0 Peanlib.PellFundGenerationFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := PellPositiveVariantReplay.target)
    PellPositiveVariantReplay.paProof.2.1 h1 PellPositiveVariantReplay.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFullSignedGenerationFormal
#print axioms Peanlib.PellFullSignedGenerationFormal.fullTargetExact
#print axioms Peanlib.PellFullSignedGenerationFormal.fullDerivation
#print axioms Peanlib.PellFullSignedGenerationFormal.fullPA
#print axioms Peanlib.PellFullSignedGenerationFormal.exportedNegative
