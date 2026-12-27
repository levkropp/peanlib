import Replay
import FaulFixedRow4Prefix3Linked
import FaulUniformPeelLinked
import FaulFixedRow4Prefix2Formal
import FaulFixedTermValueFormal
import FaulChoosePascalFormal
namespace Peanlib.FaulFixedRow4Prefix3Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (FaulFixedRow4Prefix3Linked.target))))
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
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
= 44 26
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n4
* 23 51
s 52
= 50 53
imp 54 8
all 55
imp 56 8
v n5
* 2 53
+ 59 12
= 58 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 57 65
imp 66 8
s 58
v n12
* 68 69
s 70
= 50 71
imp 72 8
all 73
imp 74 8
v n13
* 2 71
+ 77 12
= 76 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 75 83
imp 84 8
s 27
+ 86 2
= 87 58
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 58 2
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
= 50 27
imp 115 8
all 116
imp 117 8
* 49 22
s 119
= 44 120
imp 121 8
all 122
imp 123 8
* 2 120
+ 125 4
= 51 126
imp 127 8
all 128
imp 129 8
imp 130 8
imp 124 131
imp 132 8
* 49 4
s 134
+ 135 2
s 49
* 137 22
s 138
= 136 139
imp 140 8
all 141
imp 142 8
* 2 139
+ 144 134
= 51 145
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
+ 68 2
* 86 4
s 158
= 157 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 58
= 12 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 156 173
imp 174 8
imp 175 8
imp 114 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
= 50 76
imp 185 8
all 186
imp 187 8
imp 188 153
all 189
all 190
s 51
+ 192 2
v n11
s 194
* 195 4
s 196
= 193 197
imp 198 8
all 199
imp 200 8
* 2 197
+ 202 51
= 12 203
imp 204 8
all 205
imp 206 8
imp 207 8
imp 201 208
imp 209 8
imp 210 8
imp 191 211
imp 212 8
imp 213 8
imp 114 214
imp 215 8
imp 216 8
all 217
imp 218 8
imp 219 8
all 220
imp 221 8
= 50 99
imp 223 8
all 224
imp 225 8
imp 226 153
all 227
all 228
v n6
s 230
* 231 4
s 232
= 24 233
imp 234 8
all 235
imp 236 8
* 2 233
+ 238 22
= 12 239
imp 240 8
all 241
imp 242 8
imp 243 8
imp 237 244
imp 245 8
imp 246 8
imp 229 247
imp 248 8
imp 249 8
imp 114 250
imp 251 8
imp 252 8
all 253
imp 254 8
imp 255 8
all 256
imp 257 8
* 4 2
* 259 51
= 260 12
imp 261 8
imp 258 262
imp 263 8
imp 264 8
imp 222 265
imp 266 8
imp 267 8
imp 184 268
imp 269 8
imp 270 8
imp 101 271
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
imp 282 8
all 283
imp 284 8
imp 98 285
imp 286 8
imp 93 287
imp 288 8
= 12 259
imp 290 8
imp 289 291
imp 292 8
imp 293 8
imp 85 294
imp 295 8
imp 296 8
all 297
imp 298 8
imp 299 8
all 300
imp 301 8
+ 12 4
s 303
+ 304 2
s 23
* 306 51
s 307
= 305 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 303
= 58 314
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
imp 67 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 48 333
all 334
imp 335 8
imp 42 336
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
* 1 58
s 348
= 193 349
imp 350 8
all 351
imp 352 8
* 2 349
+ 354 51
= 230 355
imp 356 8
all 357
imp 358 8
imp 359 8
imp 353 360
imp 361 8
* 25 58
s 363
= 24 364
imp 365 8
all 366
imp 367 8
* 2 364
+ 369 22
= 230 370
imp 371 8
all 372
imp 373 8
imp 374 8
imp 368 375
imp 376 8
* 26 58
s 378
= 50 379
imp 380 8
all 381
imp 382 8
* 2 379
+ 384 12
= 230 385
imp 386 8
all 387
imp 388 8
imp 389 8
imp 383 390
imp 391 8
* 1 22
+ 0 393
* 27 12
+ 394 395
s 86
* 397 4
+ 396 398
= 2 399
imp 392 400
imp 377 401
imp 362 402
imp 347 403
all 404
all 405
all 406
all 407
all 408
all 409"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow4Prefix3Linked.target = (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow4Prefix2Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp Peanlib.FaulFixedRow4Prefix2Formal.fullTarget (.imp Peanlib.FaulFixedTermValueFormal.fullTarget (.imp Peanlib.FaulChoosePascalFormal.fullTarget fullTarget)))) := terminalExact ▸ FaulFixedRow4Prefix3Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := Peanlib.FaulFixedRow4Prefix2Formal.fullTarget)
    Peanlib.FaulFixedRow4Prefix2Formal.fullPA.2.1 h1 Peanlib.FaulFixedRow4Prefix2Formal.fullDerivation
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
end Peanlib.FaulFixedRow4Prefix3Formal
#print axioms Peanlib.FaulFixedRow4Prefix3Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow4Prefix3Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow4Prefix3Formal.fullPA
#print axioms Peanlib.FaulFixedRow4Prefix3Formal.exportedNegative
