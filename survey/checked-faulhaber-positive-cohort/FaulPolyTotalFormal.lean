import Replay
import FaulPolyTotalLinked
import FaulPolytermTotalLinked
namespace Peanlib.FaulPolyTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulPolyTotalLinked.target)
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
v n4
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
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
v n7
+ 66 2
v n13
= 67 68
imp 69 8
all 70
imp 71 8
v n6
+ 73 22
v n12
= 74 75
imp 72 76
+ 68 2
= 78 66
imp 79 8
all 80
imp 81 8
= 22 0
imp 82 83
imp 84 8
imp 77 85
imp 86 8
s 66
v n14
* 88 89
s 90
= 24 91
imp 92 8
all 93
imp 94 8
v n15
* 2 91
+ 97 22
= 96 98
imp 99 8
all 100
imp 101 8
imp 102 8
imp 95 103
imp 104 8
s 68
+ 106 2
= 107 66
imp 108 8
all 109
imp 110 8
= 4 0
imp 111 112
v n10
+ 114 22
v n16
= 115 116
s 1
+ 118 2
= 119 6
imp 120 8
all 121
imp 122 8
+ 13 1
= 12 124
imp 125 8
all 126
imp 127 8
imp 128 8
imp 123 129
imp 130 8
v n21
= 50 132
imp 133 8
all 134
imp 135 8
* 49 22
s 137
= 43 138
imp 139 8
all 140
imp 141 8
* 2 138
+ 143 4
= 25 144
imp 145 8
all 146
imp 147 8
imp 148 8
imp 142 149
imp 150 8
* 49 4
s 152
+ 153 2
s 49
* 155 22
s 156
= 154 157
imp 158 8
all 159
imp 160 8
* 2 157
+ 162 152
= 25 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 161 168
imp 169 8
imp 151 170
imp 136 171
all 172
all 173
s 44
+ 175 2
v n19
s 177
* 178 4
s 179
= 176 180
imp 181 8
all 182
imp 183 8
* 2 180
+ 185 44
= 12 186
imp 187 8
all 188
imp 189 8
imp 190 8
imp 184 191
imp 192 8
imp 193 8
imp 174 194
imp 195 8
imp 196 8
imp 131 197
imp 198 8
imp 199 8
all 200
imp 201 8
imp 202 8
all 203
imp 204 8
= 50 96
imp 206 8
all 207
imp 208 8
imp 209 171
all 210
all 211
+ 26 2
* 106 4
s 214
= 213 215
imp 216 8
all 217
imp 218 8
* 2 215
+ 220 25
= 12 221
imp 222 8
all 223
imp 224 8
imp 225 8
imp 219 226
imp 227 8
imp 228 8
imp 212 229
imp 230 8
imp 231 8
imp 131 232
imp 233 8
imp 234 8
all 235
imp 236 8
imp 237 8
all 238
imp 239 8
v n8
= 50 241
imp 242 8
all 243
imp 244 8
imp 245 171
all 246
all 247
s 73
* 249 4
s 250
= 24 251
imp 252 8
all 253
imp 254 8
* 2 251
+ 256 22
= 12 257
imp 258 8
all 259
imp 260 8
imp 261 8
imp 255 262
imp 263 8
imp 264 8
imp 248 265
imp 266 8
imp 267 8
imp 131 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 273 8
all 274
imp 275 8
* 4 2
* 277 44
= 278 12
imp 279 8
imp 276 280
imp 281 8
imp 282 8
imp 240 283
imp 284 8
imp 285 8
imp 205 286
imp 287 8
imp 288 8
imp 117 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 294 8
all 295
imp 296 8
imp 297 8
all 298
imp 299 8
imp 300 8
all 301
imp 302 8
imp 72 303
imp 304 8
imp 113 305
imp 306 8
* 4 116
s 308
+ 309 2
= 310 157
imp 311 8
all 312
imp 313 8
+ 162 308
= 25 315
imp 316 8
all 317
imp 318 8
imp 319 8
imp 314 320
imp 321 8
imp 151 322
imp 245 323
all 324
all 325
imp 326 265
imp 327 8
imp 328 8
imp 131 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 334 8
all 335
imp 336 8
* 12 4
* 338 2
= 25 339
imp 340 8
imp 337 341
imp 342 8
imp 343 8
imp 307 344
imp 345 8
imp 346 8
imp 105 347
imp 348 8
imp 349 8
imp 87 350
imp 351 8
imp 352 8
all 353
imp 354 8
imp 355 8
all 356
imp 357 8
imp 358 8
all 359
imp 360 8
imp 361 8
all 362
imp 363 8
+ 12 4
s 365
+ 366 2
s 23
* 368 25
s 369
= 367 370
imp 371 8
all 372
imp 373 8
* 2 370
+ 375 365
= 44 376
imp 377 8
all 378
imp 379 8
imp 380 8
imp 374 381
imp 382 8
imp 383 8
imp 364 384
imp 385 8
imp 386 8
imp 65 387
imp 388 8
imp 389 8
all 390
imp 391 8
imp 392 8
all 393
imp 394 8
imp 48 395
all 396
imp 397 8
imp 41 398
imp 399 8
imp 400 8
imp 21 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 8
all 407
imp 408 8
imp 409 8
all 410
imp 411 8
all 412
all 413
all 414
all 415
all 416"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulPolyTotalLinked.target = (.imp FaulPolytermTotalLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulPolytermTotalLinked.target fullTarget) := terminalExact ▸ FaulPolyTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulPolytermTotalLinked.target)
    FaulPolytermTotalLinked.paProof.2.1 h0 FaulPolytermTotalLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulPolyTotalFormal
#print axioms Peanlib.FaulPolyTotalFormal.fullTargetExact
#print axioms Peanlib.FaulPolyTotalFormal.fullDerivation
#print axioms Peanlib.FaulPolyTotalFormal.fullPA
#print axioms Peanlib.FaulPolyTotalFormal.exportedNegative
