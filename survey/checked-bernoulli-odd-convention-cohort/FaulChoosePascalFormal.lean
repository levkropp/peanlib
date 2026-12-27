import Replay
import FaulChoosePascalLinked
import FaulChooseInnerStepLinked
import FaulChooseUniqueLinked
namespace Peanlib.FaulChoosePascalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulChoosePascalLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 3 166
imp 227 6
all 228
imp 229 6
= 2 11
imp 230 231
= 167 0
imp 233 6
all 234
imp 235 6
+ 168 4
= 237 21
s 121
= 43 239
imp 240 6
all 241
imp 242 6
imp 243 85
all 244
all 245
s 130
* 247 10
s 248
= 3 249
imp 250 6
all 251
imp 252 6
* 2 249
+ 254 0
= 32 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 253 260
imp 261 6
imp 262 6
imp 246 263
imp 264 6
imp 265 6
imp 41 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
* 196 0
= 275 32
imp 276 6
imp 195 277
imp 278 6
imp 279 6
imp 274 280
imp 281 6
imp 282 6
imp 120 283
imp 284 6
imp 285 6
imp 238 286
imp 287 6
imp 288 6
all 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 236 300
imp 301 6
imp 232 302
imp 303 6
s 1
+ 305 2
= 306 166
imp 307 6
all 308
imp 309 6
+ 10 2
= 311 11
imp 310 312
= 167 1
imp 314 6
all 315
imp 316 6
s 21
= 237 318
s 44
= 43 320
imp 321 6
all 322
imp 323 6
imp 324 85
all 325
all 326
s 93
* 328 10
s 329
= 91 330
imp 331 6
all 332
imp 333 6
* 2 330
+ 335 89
= 32 336
imp 337 6
all 338
imp 339 6
imp 340 6
imp 334 341
imp 342 6
imp 343 6
imp 327 344
imp 345 6
imp 346 6
imp 41 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 6
all 353
imp 354 6
+ 89 0
* 196 356
= 357 32
imp 358 6
imp 195 359
imp 360 6
imp 361 6
imp 274 362
imp 363 6
imp 364 6
imp 355 365
imp 366 6
imp 367 6
imp 319 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
imp 376 6
all 377
imp 378 6
imp 379 6
all 380
imp 381 6
imp 317 382
imp 383 6
imp 313 384
imp 385 6
imp 304 386
imp 226 387
all 388
all 389
all 390
all 391"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulChoosePascalLinked.target = (.imp FaulChooseInnerStepLinked.target (.imp FaulChooseUniqueLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulChooseInnerStepLinked.target (.imp FaulChooseUniqueLinked.target fullTarget)) := terminalExact ▸ FaulChoosePascalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulChooseInnerStepLinked.target)
    FaulChooseInnerStepLinked.paProof.2.1 h0 FaulChooseInnerStepLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulChooseUniqueLinked.target)
    FaulChooseUniqueLinked.paProof.2.1 h1 FaulChooseUniqueLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulChoosePascalFormal
#print axioms Peanlib.FaulChoosePascalFormal.fullTargetExact
#print axioms Peanlib.FaulChoosePascalFormal.fullDerivation
#print axioms Peanlib.FaulChoosePascalFormal.fullPA
#print axioms Peanlib.FaulChoosePascalFormal.exportedNegative
