import Replay
import FaulFixedRow4Prefix2Linked
import FaulOddSecondSumFormal
namespace Peanlib.FaulFixedRow4Prefix2Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulFixedRow4Prefix2Linked.target)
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
v n4
* 23 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 57
v n11
* 67 68
s 69
= 49 70
imp 71 8
all 72
imp 73 8
v n12
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
s 26
s 85
+ 86 2
= 87 57
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 57 2
= 94 85
imp 95 8
all 96
imp 97 8
v n8
+ 99 22
= 100 85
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
= 49 85
imp 115 8
all 116
imp 117 8
* 48 22
s 119
= 43 120
imp 121 8
all 122
imp 123 8
* 2 120
+ 125 4
= 50 126
imp 127 8
all 128
imp 129 8
imp 130 8
imp 124 131
imp 132 8
* 48 4
s 134
+ 135 2
s 48
* 137 22
s 138
= 136 139
imp 140 8
all 141
imp 142 8
* 2 139
+ 144 134
= 50 145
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
+ 67 2
* 86 4
s 158
= 157 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 57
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
v n13
= 49 185
imp 186 8
all 187
imp 188 8
imp 189 153
all 190
all 191
s 50
+ 193 2
s 68
* 195 4
s 196
= 194 197
imp 198 8
all 199
imp 200 8
* 2 197
+ 202 50
= 12 203
imp 204 8
all 205
imp 206 8
imp 207 8
imp 201 208
imp 209 8
imp 210 8
imp 192 211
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
= 49 99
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
* 259 50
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
imp 84 294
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
* 306 50
s 307
= 305 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 303
= 57 314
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
imp 66 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 47 333
all 334
imp 335 8
imp 41 336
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
* 1 50
s 348
= 24 349
imp 350 8
all 351
imp 352 8
* 2 349
+ 354 22
= 57 355
imp 356 8
all 357
imp 358 8
imp 359 8
imp 353 360
imp 361 8
* 25 50
s 363
= 49 364
imp 365 8
all 366
imp 367 8
* 2 364
+ 369 12
= 57 370
imp 371 8
all 372
imp 373 8
imp 374 8
imp 368 375
imp 376 8
* 1 12
+ 0 378
* 85 4
+ 379 380
= 2 381
imp 377 382
imp 362 383
imp 347 384
all 385
all 386
all 387
all 388
all 389"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow4Prefix2Linked.target = (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := terminalExact ▸ FaulFixedRow4Prefix2Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddSecondSumFormal.fullTarget)
    Peanlib.FaulOddSecondSumFormal.fullPA.2.1 h0 Peanlib.FaulOddSecondSumFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRow4Prefix2Formal
#print axioms Peanlib.FaulFixedRow4Prefix2Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow4Prefix2Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow4Prefix2Formal.fullPA
#print axioms Peanlib.FaulFixedRow4Prefix2Formal.exportedNegative
