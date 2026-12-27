import Replay
import FaulFixedRow2Linked
import FaulOddSecondSumFormal
namespace Peanlib.FaulFixedRow2Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulFixedRow2Linked.target)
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
+ 26 2
= 85 57
imp 86 8
all 87
imp 88 8
= 2 0
imp 89 90
+ 57 2
= 92 25
imp 93 8
all 94
imp 95 8
v n8
+ 97 22
= 98 25
+ 25 2
= 100 6
imp 101 8
all 102
imp 103 8
+ 13 1
= 12 105
imp 106 8
all 107
imp 108 8
imp 109 8
imp 104 110
imp 111 8
= 49 25
imp 113 8
all 114
imp 115 8
* 48 22
s 117
= 43 118
imp 119 8
all 120
imp 121 8
* 2 118
+ 123 4
= 50 124
imp 125 8
all 126
imp 127 8
imp 128 8
imp 122 129
imp 130 8
* 48 4
s 132
+ 133 2
s 48
* 135 22
s 136
= 134 137
imp 138 8
all 139
imp 140 8
* 2 137
+ 142 132
= 50 143
imp 144 8
all 145
imp 146 8
imp 147 8
imp 141 148
imp 149 8
imp 131 150
imp 116 151
all 152
all 153
+ 67 2
= 155 28
imp 156 8
all 157
imp 158 8
+ 33 57
= 12 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 159 165
imp 166 8
imp 167 8
imp 154 168
imp 169 8
imp 170 8
imp 112 171
imp 172 8
imp 173 8
all 174
imp 175 8
imp 176 8
all 177
imp 178 8
v n13
= 49 180
imp 181 8
all 182
imp 183 8
imp 184 151
all 185
all 186
s 50
+ 188 2
s 68
* 190 4
s 191
= 189 192
imp 193 8
all 194
imp 195 8
* 2 192
+ 197 50
= 12 198
imp 199 8
all 200
imp 201 8
imp 202 8
imp 196 203
imp 204 8
imp 205 8
imp 187 206
imp 207 8
imp 208 8
imp 112 209
imp 210 8
imp 211 8
all 212
imp 213 8
imp 214 8
all 215
imp 216 8
= 49 97
imp 218 8
all 219
imp 220 8
imp 221 151
all 222
all 223
v n6
s 225
* 226 4
s 227
= 24 228
imp 229 8
all 230
imp 231 8
* 2 228
+ 233 22
= 12 234
imp 235 8
all 236
imp 237 8
imp 238 8
imp 232 239
imp 240 8
imp 241 8
imp 224 242
imp 243 8
imp 244 8
imp 112 245
imp 246 8
imp 247 8
all 248
imp 249 8
imp 250 8
all 251
imp 252 8
* 4 2
* 254 50
= 255 12
imp 256 8
imp 253 257
imp 258 8
imp 259 8
imp 217 260
imp 261 8
imp 262 8
imp 179 263
imp 264 8
imp 265 8
imp 99 266
imp 267 8
imp 268 8
all 269
imp 270 8
imp 271 8
all 272
imp 273 8
imp 274 8
all 275
imp 276 8
imp 277 8
all 278
imp 279 8
imp 96 280
imp 281 8
imp 91 282
imp 283 8
= 12 254
imp 285 8
imp 284 286
imp 287 8
imp 288 8
imp 84 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 294 8
all 295
imp 296 8
+ 12 4
s 298
+ 299 2
s 23
* 301 50
s 302
= 300 303
imp 304 8
all 305
imp 306 8
* 2 303
+ 308 298
= 57 309
imp 310 8
all 311
imp 312 8
imp 313 8
imp 307 314
imp 315 8
imp 316 8
imp 297 317
imp 318 8
imp 319 8
imp 66 320
imp 321 8
imp 322 8
all 323
imp 324 8
imp 325 8
all 326
imp 327 8
imp 47 328
all 329
imp 330 8
imp 41 331
imp 332 8
imp 333 8
imp 21 334
imp 335 8
imp 336 8
all 337
imp 338 8
imp 339 8
all 340
imp 341 8
* 1 50
s 343
= 24 344
imp 345 8
all 346
imp 347 8
* 2 344
+ 349 22
= 57 350
imp 351 8
all 352
imp 353 8
imp 354 8
imp 348 355
imp 356 8
* 25 50
s 358
= 49 359
imp 360 8
all 361
imp 362 8
* 2 359
+ 364 12
= 57 365
imp 366 8
all 367
imp 368 8
imp 369 8
imp 363 370
imp 371 8
* 1 12
+ 0 373
* 25 4
+ 374 375
= 2 376
imp 372 377
imp 357 378
imp 342 379
all 380
all 381
all 382
all 383
all 384"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow2Linked.target = (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.FaulOddSecondSumFormal.fullTarget fullTarget) := terminalExact ▸ FaulFixedRow2Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.FaulOddSecondSumFormal.fullTarget)
    Peanlib.FaulOddSecondSumFormal.fullPA.2.1 h0 Peanlib.FaulOddSecondSumFormal.fullDerivation
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRow2Formal
#print axioms Peanlib.FaulFixedRow2Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow2Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow2Formal.fullPA
#print axioms Peanlib.FaulFixedRow2Formal.exportedNegative
