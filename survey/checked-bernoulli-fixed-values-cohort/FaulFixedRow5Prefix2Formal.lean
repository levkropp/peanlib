import Replay
import FaulFixedRow5Prefix2Linked
import FaulOddSecondSumFormal
namespace Peanlib.FaulFixedRow5Prefix2Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulFixedRow5Prefix2Linked.target)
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
s 86
+ 87 2
= 88 57
imp 89 8
all 90
imp 91 8
= 2 0
imp 92 93
+ 57 2
= 95 86
imp 96 8
all 97
imp 98 8
v n8
+ 100 22
= 101 86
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
= 49 86
imp 116 8
all 117
imp 118 8
* 48 22
s 120
= 43 121
imp 122 8
all 123
imp 124 8
* 2 121
+ 126 4
= 50 127
imp 128 8
all 129
imp 130 8
imp 131 8
imp 125 132
imp 133 8
* 48 4
s 135
+ 136 2
s 48
* 138 22
s 139
= 137 140
imp 141 8
all 142
imp 143 8
* 2 140
+ 145 135
= 50 146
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
+ 67 2
* 87 4
s 159
= 158 160
imp 161 8
all 162
imp 163 8
* 2 160
+ 165 57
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
v n13
= 49 186
imp 187 8
all 188
imp 189 8
imp 190 154
all 191
all 192
s 50
+ 194 2
s 68
* 196 4
s 197
= 195 198
imp 199 8
all 200
imp 201 8
* 2 198
+ 203 50
= 12 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 202 209
imp 210 8
imp 211 8
imp 193 212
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
= 49 100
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
* 260 50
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
imp 84 295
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
* 307 50
s 308
= 306 309
imp 310 8
all 311
imp 312 8
* 2 309
+ 314 304
= 57 315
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
imp 66 326
imp 327 8
imp 328 8
all 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 47 334
all 335
imp 336 8
imp 41 337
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
* 1 50
s 349
= 24 350
imp 351 8
all 352
imp 353 8
* 2 350
+ 355 22
= 57 356
imp 357 8
all 358
imp 359 8
imp 360 8
imp 354 361
imp 362 8
* 25 50
s 364
= 49 365
imp 366 8
all 367
imp 368 8
* 2 365
+ 370 12
= 57 371
imp 372 8
all 373
imp 374 8
imp 375 8
imp 369 376
imp 377 8
* 1 12
+ 0 379
* 86 4
+ 380 381
= 2 382
imp 378 383
imp 363 384
imp 348 385
all 386
all 387
all 388
all 389
all 390"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow5Prefix2Linked.target = (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := terminalExact ▸ FaulFixedRow5Prefix2Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddSecondSumFormal.fullTarget)
    Peanlib.FaulOddSecondSumFormal.fullPA.2.1 h0 Peanlib.FaulOddSecondSumFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRow5Prefix2Formal
#print axioms Peanlib.FaulFixedRow5Prefix2Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow5Prefix2Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow5Prefix2Formal.fullPA
#print axioms Peanlib.FaulFixedRow5Prefix2Formal.exportedNegative
