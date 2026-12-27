import Replay
import FaulOddSecondSumLinked
import FaulUniformPeelLinked
import FaulOddFirstSumFormal
import FaulOddSecondTermFormal
namespace Peanlib.FaulOddSecondSumFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulOddSecondSumLinked.target)))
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
v n5
s 22
+ 23 2
s 1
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
= 43 25
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n3
s 50
v n4
* 51 52
s 53
= 49 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 22 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n12
* 23 68
s 69
= 49 70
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
v n11
s 85
+ 86 2
= 87 22
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 22 2
= 94 85
imp 95 8
all 96
imp 97 8
v n8
+ 99 50
v n14
= 100 101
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
v n19
= 49 116
imp 117 8
all 118
imp 119 8
* 48 50
s 121
= 43 122
imp 123 8
all 124
imp 125 8
* 2 122
+ 127 4
= 52 128
imp 129 8
all 130
imp 131 8
imp 132 8
imp 126 133
imp 134 8
* 48 4
s 136
+ 137 2
s 48
* 139 50
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 2 141
+ 146 136
= 52 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 135 154
imp 120 155
all 156
all 157
v n17
s 159
* 160 4
s 161
= 24 162
imp 163 8
all 164
imp 165 8
* 2 162
+ 167 22
= 12 168
imp 169 8
all 170
imp 171 8
imp 172 8
imp 166 173
imp 174 8
imp 175 8
imp 158 176
imp 177 8
imp 178 8
imp 115 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 184 8
all 185
imp 186 8
= 49 75
imp 188 8
all 189
imp 190 8
imp 191 155
all 192
all 193
s 52
+ 195 2
* 86 4
s 197
= 196 198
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
imp 194 212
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
= 49 99
imp 224 8
all 225
imp 226 8
imp 227 155
all 228
all 229
+ 51 2
v n6
s 232
* 233 4
s 234
= 231 235
imp 236 8
all 237
imp 238 8
* 2 235
+ 240 50
= 12 241
imp 242 8
all 243
imp 244 8
imp 245 8
imp 239 246
imp 247 8
imp 248 8
imp 230 249
imp 250 8
imp 251 8
imp 115 252
imp 253 8
imp 254 8
all 255
imp 256 8
imp 257 8
all 258
imp 259 8
* 4 2
* 261 52
= 262 12
imp 263 8
imp 260 264
imp 265 8
imp 266 8
imp 223 267
imp 268 8
imp 269 8
imp 187 270
imp 271 8
imp 272 8
imp 102 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 98 287
imp 288 8
imp 93 289
imp 290 8
= 12 261
imp 292 8
imp 291 293
imp 294 8
imp 295 8
imp 84 296
imp 297 8
imp 298 8
all 299
imp 300 8
imp 301 8
all 302
imp 303 8
+ 12 4
s 305
+ 306 2
s 51
* 308 52
s 309
= 307 310
imp 311 8
all 312
imp 313 8
* 2 310
+ 315 305
= 22 316
imp 317 8
all 318
imp 319 8
imp 320 8
imp 314 321
imp 322 8
imp 323 8
imp 304 324
imp 325 8
imp 326 8
imp 67 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 47 335
all 336
imp 337 8
imp 41 338
imp 339 8
imp 340 8
imp 21 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
* 1 22
s 350
= 49 351
imp 352 8
all 353
imp 354 8
* 2 351
+ 356 12
= 232 357
imp 358 8
all 359
imp 360 8
imp 361 8
imp 355 362
imp 363 8
* 25 22
s 365
= 43 366
imp 367 8
all 368
imp 369 8
* 2 366
+ 371 4
= 232 372
imp 373 8
all 374
imp 375 8
imp 376 8
imp 370 377
imp 378 8
* 50 2
+ 4 380
= 12 381
imp 379 382
imp 364 383
imp 349 384
all 385
all 386
all 387
all 388
all 389
all 390"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulOddSecondSumLinked.target = (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddFirstSumFormal.fullTarget (.imp Peanlib.FaulOddSecondTermFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulOddFirstSumFormal.fullTarget (.imp Peanlib.FaulOddSecondTermFormal.fullTarget fullTarget))) := terminalExact ▸ FaulOddSecondSumLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulOddFirstSumFormal.fullTarget)
    Peanlib.FaulOddFirstSumFormal.fullPA.2.1 h1 Peanlib.FaulOddFirstSumFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulOddSecondTermFormal.fullTarget)
    Peanlib.FaulOddSecondTermFormal.fullPA.2.1 h2 Peanlib.FaulOddSecondTermFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulOddSecondSumFormal
#print axioms Peanlib.FaulOddSecondSumFormal.fullTargetExact
#print axioms Peanlib.FaulOddSecondSumFormal.fullDerivation
#print axioms Peanlib.FaulOddSecondSumFormal.fullPA
#print axioms Peanlib.FaulOddSecondSumFormal.exportedNegative
