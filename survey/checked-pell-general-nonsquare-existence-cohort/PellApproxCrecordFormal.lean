import Replay
import PellApproxCrecordLinked
import PellApproxItotalLinked
import PellApproxIbaseLinked
import PellApproxIcubeLinked
import PellApproxInextLinked
import PellApproxEunboundedFormal
import PellApproxLnormLinked
namespace Peanlib.PellApproxCrecordFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellApproxCrecordLinked.target))))))
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
v n17
= 33 34
imp 35 6
all 36
imp 37 6
s 16
+ 39 2
v n3
* 32 41
s 42
= 40 43
imp 44 6
all 45
imp 46 6
v n4
* 2 43
+ 49 16
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
s 14
* 16 58
s 59
+ 60 2
s 32
* 62 41
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 2 64
+ 69 59
= 48 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 38 78
all 79
all 80
s 41
+ 82 2
v n15
s 84
* 85 16
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 2 87
+ 92 41
= 4 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 31 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
v n5
= 33 113
imp 114 6
all 115
imp 116 6
s 58
v n18
* 118 119
s 118
+ 120 121
* 16 122
s 123
+ 124 2
= 125 64
imp 126 6
all 127
imp 128 6
+ 69 123
= 48 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 129 135
imp 136 6
imp 57 137
imp 117 138
all 139
all 140
v n13
s 142
+ 143 2
* 82 16
s 145
= 144 146
imp 147 6
all 148
imp 149 6
* 2 146
+ 151 142
= 4 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 150 157
imp 158 6
imp 159 6
imp 141 160
imp 161 6
imp 162 6
imp 31 163
imp 164 6
imp 165 6
all 166
imp 167 6
imp 168 6
all 169
imp 170 6
imp 171 6
imp 112 172
imp 173 6
imp 174 6
all 175
imp 176 6
s 34
= 33 178
imp 179 6
all 180
imp 181 6
imp 182 78
all 183
all 184
s 85
* 186 16
s 187
= 83 188
imp 189 6
all 190
imp 191 6
* 2 188
+ 193 41
= 4 194
imp 195 6
all 196
imp 197 6
imp 198 6
imp 192 199
imp 200 6
imp 201 6
imp 185 202
imp 203 6
imp 204 6
imp 31 205
imp 206 6
imp 207 6
all 208
imp 209 6
imp 210 6
all 211
imp 212 6
v n12
s 214
+ 215 2
= 216 146
imp 217 6
all 218
imp 219 6
+ 151 214
= 4 221
imp 222 6
all 223
imp 224 6
imp 225 6
imp 220 226
imp 227 6
imp 228 6
imp 141 229
imp 230 6
imp 231 6
imp 31 232
imp 233 6
imp 234 6
all 235
imp 236 6
imp 237 6
all 238
imp 239 6
imp 240 6
imp 213 241
imp 242 6
imp 243 6
all 244
imp 245 6
v n10
s 247
+ 248 2
v n7
= 249 250
imp 251 6
all 252
imp 253 6
+ 250 2
v n9
= 255 256
imp 257 6
all 258
imp 259 6
v n8
+ 261 2
* 142 250
= 262 263
imp 264 6
all 265
imp 266 6
* 113 48
= 268 0
* 250 250
+ 270 48
v n6
* 272 272
* 214 273
+ 274 113
= 271 275
+ 272 113
= 3 277
imp 278 6
all 279
imp 280 6
s 277
+ 282 2
* 118 142
+ 284 14
= 283 285
imp 286 6
all 287
imp 288 6
imp 289 6
imp 281 290
imp 291 6
imp 292 6
imp 276 293
imp 294 6
imp 295 6
imp 269 296
imp 297 6
s 48
+ 299 2
= 300 277
imp 301 6
all 302
imp 303 6
+ 113 48
* 305 16
+ 306 41
= 307 250
imp 308 6
imp 304 309
imp 310 6
= 83 277
imp 312 6
all 313
imp 314 6
* 305 2
+ 316 4
= 317 272
imp 318 6
imp 315 319
imp 320 6
s 272
+ 322 2
= 323 285
imp 324 6
all 325
imp 326 6
s 113
+ 328 2
= 329 285
imp 330 6
all 331
imp 332 6
= 300 285
imp 334 6
all 335
imp 336 6
= 83 285
imp 338 6
all 339
imp 340 6
* 118 214
+ 342 14
* 343 113
+ 344 48
* 343 345
+ 346 41
* 343 347
+ 348 4
= 247 349
imp 350 6
imp 341 351
imp 352 6
imp 353 6
imp 337 354
imp 355 6
imp 356 6
imp 333 357
imp 358 6
imp 359 6
imp 327 360
imp 361 6
imp 362 6
imp 321 363
imp 364 6
imp 365 6
imp 311 366
imp 367 6
imp 368 6
imp 298 369
imp 370 6
imp 371 6
imp 267 372
imp 373 6
imp 374 6
imp 260 375
imp 376 6
imp 377 6
imp 254 378
imp 379 6
imp 380 6
imp 246 381
imp 382 6
imp 383 6
imp 177 384
imp 385 6
imp 386 6
all 387
imp 388 6
imp 389 6
all 390
imp 391 6
imp 392 6
all 393
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 416 6
all 417
imp 418 6
imp 13 419
imp 9 420
all 421
all 422"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxCrecordLinked.target = (.imp PellApproxItotalLinked.target (.imp PellApproxIbaseLinked.target (.imp PellApproxIcubeLinked.target (.imp PellApproxInextLinked.target (.imp Peanlib.PellApproxEunboundedFormal.fullTarget (.imp PellApproxLnormLinked.target fullTarget)))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxItotalLinked.target (.imp PellApproxIbaseLinked.target (.imp PellApproxIcubeLinked.target (.imp PellApproxInextLinked.target (.imp Peanlib.PellApproxEunboundedFormal.fullTarget (.imp PellApproxLnormLinked.target fullTarget)))))) := terminalExact ▸ PellApproxCrecordLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxItotalLinked.target)
    PellApproxItotalLinked.paProof.2.1 h0 PellApproxItotalLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := PellApproxIbaseLinked.target)
    PellApproxIbaseLinked.paProof.2.1 h1 PellApproxIbaseLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := PellApproxIcubeLinked.target)
    PellApproxIcubeLinked.paProof.2.1 h2 PellApproxIcubeLinked.paProof.2.2
  have h4 := Derives.app (m := .pa) (a := PellApproxInextLinked.target)
    PellApproxInextLinked.paProof.2.1 h3 PellApproxInextLinked.paProof.2.2
  have h5 := Derives.app (m := .pa) (a := Peanlib.PellApproxEunboundedFormal.fullTarget)
    Peanlib.PellApproxEunboundedFormal.fullPA.2.1 h4 Peanlib.PellApproxEunboundedFormal.fullDerivation
  have h6 := Derives.app (m := .pa) (a := PellApproxLnormLinked.target)
    PellApproxLnormLinked.paProof.2.1 h5 PellApproxLnormLinked.paProof.2.2
  exact h6
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxCrecordFormal
#print axioms Peanlib.PellApproxCrecordFormal.fullTargetExact
#print axioms Peanlib.PellApproxCrecordFormal.fullDerivation
#print axioms Peanlib.PellApproxCrecordFormal.fullPA
#print axioms Peanlib.PellApproxCrecordFormal.exportedNegative
