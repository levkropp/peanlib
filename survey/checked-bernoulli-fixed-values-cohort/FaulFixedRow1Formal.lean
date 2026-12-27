import Replay
import FaulFixedRow1Linked
import FaulUniformPeelLinked
import FaulUniformZeroLinked
import FaulFixedTermValueFormal
namespace Peanlib.FaulFixedRow1Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (FaulFixedRow1Linked.target)))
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
* 25 4
s 26
= 24 27
imp 28 8
all 29
imp 30 8
* 2 27
+ 32 22
= 12 33
imp 34 8
all 35
imp 36 8
imp 37 8
imp 31 38
imp 39 8
s 4
+ 41 2
= 42 1
imp 43 8
all 44
imp 45 8
s 12
+ 47 2
v n4
* 23 49
s 50
= 48 51
imp 52 8
all 53
imp 54 8
v n5
* 2 51
+ 57 12
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 55 63
imp 64 8
s 56
v n10
* 66 67
s 68
= 48 69
imp 70 8
all 71
imp 72 8
v n11
* 2 69
+ 75 12
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
+ 25 2
= 84 56
imp 85 8
all 86
imp 87 8
= 2 0
imp 88 89
+ 56 2
= 91 1
imp 92 8
all 93
imp 94 8
v n8
+ 96 22
= 97 1
= 84 6
imp 99 8
all 100
imp 101 8
+ 13 1
= 12 103
imp 104 8
all 105
imp 106 8
imp 107 8
imp 102 108
imp 109 8
= 48 1
imp 111 8
all 112
imp 113 8
* 47 22
s 115
= 42 116
imp 117 8
all 118
imp 119 8
* 2 116
+ 121 4
= 49 122
imp 123 8
all 124
imp 125 8
imp 126 8
imp 120 127
imp 128 8
* 47 4
s 130
+ 131 2
s 47
* 133 22
s 134
= 132 135
imp 136 8
all 137
imp 138 8
* 2 135
+ 140 130
= 49 141
imp 142 8
all 143
imp 144 8
imp 145 8
imp 139 146
imp 147 8
imp 129 148
imp 114 149
all 150
all 151
+ 66 2
= 153 27
imp 154 8
all 155
imp 156 8
+ 32 56
= 12 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 157 163
imp 164 8
imp 165 8
imp 152 166
imp 167 8
imp 168 8
imp 110 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 174 8
all 175
imp 176 8
v n13
= 48 178
imp 179 8
all 180
imp 181 8
imp 182 149
all 183
all 184
s 49
+ 186 2
s 74
* 188 4
s 189
= 187 190
imp 191 8
all 192
imp 193 8
* 2 190
+ 195 49
= 12 196
imp 197 8
all 198
imp 199 8
imp 200 8
imp 194 201
imp 202 8
imp 203 8
imp 185 204
imp 205 8
imp 206 8
imp 110 207
imp 208 8
imp 209 8
all 210
imp 211 8
imp 212 8
all 213
imp 214 8
= 48 96
imp 216 8
all 217
imp 218 8
imp 219 149
all 220
all 221
v n6
s 223
* 224 4
s 225
= 24 226
imp 227 8
all 228
imp 229 8
* 2 226
+ 231 22
= 12 232
imp 233 8
all 234
imp 235 8
imp 236 8
imp 230 237
imp 238 8
imp 239 8
imp 222 240
imp 241 8
imp 242 8
imp 110 243
imp 244 8
imp 245 8
all 246
imp 247 8
imp 248 8
all 249
imp 250 8
* 4 2
* 252 49
= 253 12
imp 254 8
imp 251 255
imp 256 8
imp 257 8
imp 215 258
imp 259 8
imp 260 8
imp 177 261
imp 262 8
imp 263 8
imp 98 264
imp 265 8
imp 266 8
all 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 95 278
imp 279 8
imp 90 280
imp 281 8
= 12 252
imp 283 8
imp 282 284
imp 285 8
imp 286 8
imp 83 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 292 8
all 293
imp 294 8
+ 12 4
s 296
+ 297 2
s 23
* 299 49
s 300
= 298 301
imp 302 8
all 303
imp 304 8
* 2 301
+ 306 296
= 56 307
imp 308 8
all 309
imp 310 8
imp 311 8
imp 305 312
imp 313 8
imp 314 8
imp 295 315
imp 316 8
imp 317 8
imp 65 318
imp 319 8
imp 320 8
all 321
imp 322 8
imp 323 8
all 324
imp 325 8
imp 46 326
all 327
imp 328 8
imp 40 329
imp 330 8
imp 331 8
imp 21 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
* 1 22
s 341
= 48 342
imp 343 8
all 344
imp 345 8
* 2 342
+ 347 12
= 49 348
imp 349 8
all 350
imp 351 8
imp 352 8
imp 346 353
imp 354 8
+ 0 5
= 2 356
imp 355 357
imp 340 358
all 359
all 360
all 361
all 362"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedRow1Linked.target = (.imp FaulUniformPeelLinked.target (.imp FaulUniformZeroLinked.target (.imp Peanlib.FaulFixedTermValueFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulUniformPeelLinked.target (.imp FaulUniformZeroLinked.target (.imp Peanlib.FaulFixedTermValueFormal.fullTarget fullTarget))) := terminalExact ▸ FaulFixedRow1Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulUniformPeelLinked.target)
    FaulUniformPeelLinked.paProof.2.1 h0 FaulUniformPeelLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulUniformZeroLinked.target)
    FaulUniformZeroLinked.paProof.2.1 h1 FaulUniformZeroLinked.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.FaulFixedTermValueFormal.fullTarget)
    Peanlib.FaulFixedTermValueFormal.fullPA.2.1 h2 Peanlib.FaulFixedTermValueFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedRow1Formal
#print axioms Peanlib.FaulFixedRow1Formal.fullTargetExact
#print axioms Peanlib.FaulFixedRow1Formal.fullDerivation
#print axioms Peanlib.FaulFixedRow1Formal.fullPA
#print axioms Peanlib.FaulFixedRow1Formal.exportedNegative
