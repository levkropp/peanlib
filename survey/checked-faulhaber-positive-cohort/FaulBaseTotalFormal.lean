import Replay
import FaulBaseTotalLinked
import FaulWtermTotalLinked
namespace Peanlib.FaulBaseTotalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulBaseTotalLinked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n3
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n4
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
z
s 30
s 31
+ 32 2
* 31 10
s 34
= 33 35
imp 36 6
all 37
imp 38 6
* 2 35
+ 40 31
= 0 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 39 46
imp 47 6
v n14
= 3 49
imp 50 6
all 51
imp 52 6
* 1 10
s 54
+ 55 2
s 1
* 57 13
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 20 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 29 72
imp 53 73
all 74
all 75
v n7
s 77
+ 78 2
v n12
s 80
* 81 10
s 82
= 79 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 77
= 0 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 76 97
imp 98 6
imp 99 6
imp 48 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
v n11
s 109
= 3 110
imp 111 6
all 112
imp 113 6
imp 114 73
all 115
all 116
v n6
s 118
+ 119 2
v n9
s 121
s 122
* 123 10
s 124
= 120 125
imp 126 6
all 127
imp 128 6
* 2 125
+ 130 118
= 0 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 129 136
imp 137 6
imp 138 6
imp 117 139
imp 140 6
imp 141 6
imp 48 142
imp 143 6
imp 144 6
all 145
imp 146 6
imp 147 6
all 148
imp 149 6
= 13 30
= 0 30
imp 151 152
+ 31 2
= 154 20
imp 155 6
all 156
imp 157 6
= 12 4
imp 159 6
all 160
imp 161 6
* 20 13
+ 163 2
= 164 4
imp 165 6
imp 162 166
imp 167 6
imp 168 6
all 169
imp 170 6
imp 158 171
imp 172 6
imp 153 173
imp 174 6
= 79 77
imp 176 6
all 177
imp 178 6
= 10 30
imp 179 180
+ 77 2
= 182 77
imp 183 6
all 184
imp 185 6
v n10
+ 187 13
= 188 187
v n15
= 3 190
imp 191 6
all 192
imp 193 6
imp 194 73
all 195
all 196
s 4
+ 198 2
v n13
s 200
* 201 10
s 202
= 199 203
imp 204 6
all 205
imp 206 6
* 2 203
+ 208 4
= 0 209
imp 210 6
all 211
imp 212 6
imp 213 6
imp 207 214
imp 215 6
imp 216 6
imp 197 217
imp 218 6
imp 219 6
imp 48 220
imp 221 6
imp 222 6
all 223
imp 224 6
imp 225 6
all 226
imp 227 6
s 20
+ 229 2
= 230 203
imp 231 6
all 232
imp 233 6
+ 208 20
= 0 235
imp 236 6
all 237
imp 238 6
imp 239 6
imp 234 240
imp 241 6
imp 242 6
imp 197 243
imp 244 6
imp 245 6
imp 48 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 251 6
all 252
imp 253 6
v n8
= 3 255
imp 256 6
all 257
imp 258 6
imp 259 73
all 260
all 261
s 13
+ 263 2
* 119 10
s 265
= 264 266
imp 267 6
all 268
imp 269 6
* 2 266
+ 271 13
= 0 272
imp 273 6
all 274
imp 275 6
imp 276 6
imp 270 277
imp 278 6
imp 279 6
imp 262 280
imp 281 6
imp 282 6
imp 48 283
imp 284 6
imp 285 6
all 286
imp 287 6
imp 288 6
all 289
imp 290 6
* 10 2
* 292 4
= 293 0
imp 294 6
imp 291 295
imp 296 6
imp 297 6
imp 254 298
imp 299 6
imp 300 6
imp 228 301
imp 302 6
imp 303 6
imp 189 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 309 6
all 310
imp 311 6
imp 312 6
all 313
imp 314 6
imp 315 6
all 316
imp 317 6
imp 186 318
imp 319 6
imp 181 320
imp 321 6
* 78 109
s 323
= 12 324
imp 325 6
all 326
imp 327 6
* 2 324
+ 329 10
= 80 330
imp 331 6
all 332
imp 333 6
imp 334 6
imp 328 335
imp 336 6
* 0 10
* 338 2
= 4 339
imp 340 6
imp 337 341
imp 342 6
imp 343 6
imp 322 344
imp 345 6
imp 346 6
imp 175 347
imp 348 6
imp 349 6
imp 150 350
imp 351 6
imp 352 6
imp 108 353
imp 354 6
imp 355 6
all 356
imp 357 6
imp 358 6
all 359
imp 360 6
imp 361 6
all 362
imp 363 6
imp 364 6
all 365
imp 366 6
imp 367 6
all 368
imp 369 6
imp 29 370
imp 9 371
all 372
all 373
imp 374 6
all 375
imp 376 6
imp 377 6
all 378
imp 379 6
all 380
all 381
all 382"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulBaseTotalLinked.target = (.imp FaulWtermTotalLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulWtermTotalLinked.target fullTarget) := terminalExact ▸ FaulBaseTotalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulWtermTotalLinked.target)
    FaulWtermTotalLinked.paProof.2.1 h0 FaulWtermTotalLinked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulBaseTotalFormal
#print axioms Peanlib.FaulBaseTotalFormal.fullTargetExact
#print axioms Peanlib.FaulBaseTotalFormal.fullDerivation
#print axioms Peanlib.FaulBaseTotalFormal.fullPA
#print axioms Peanlib.FaulBaseTotalFormal.exportedNegative
