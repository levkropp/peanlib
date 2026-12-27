import Replay
import FaulDoubleSignCellsLinked
import FaulOddSwapEntry1Linked
import FaulOddSwapEntry0Linked
namespace Peanlib.FaulDoubleSignCellsFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (FaulDoubleSignCellsLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n2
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
s 10
+ 11 2
v n10
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n11
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n4
s 30
v n16
* 31 32
s 33
= 3 34
imp 35 6
all 36
imp 37 6
v n17
* 2 34
+ 40 0
= 39 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 38 46
imp 47 6
v n14
* 31 49
s 50
= 12 51
imp 52 6
all 53
imp 54 6
v n15
* 2 51
+ 57 10
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
+ 2 2
= 30 66
imp 67 6
all 68
imp 69 6
= 0 10
imp 70 71
imp 70 6
= 0 2
imp 73 74
imp 75 6
imp 72 76
imp 77 6
imp 78 6
imp 65 79
imp 80 6
imp 81 6
imp 48 82
imp 83 6
imp 84 6
all 85
imp 86 6
imp 87 6
all 88
imp 89 6
imp 29 90
imp 9 91
all 92
all 93
v n8
* 1 95
s 96
= 12 97
imp 98 6
all 99
imp 100 6
v n9
* 2 97
+ 103 10
= 102 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 101 109
imp 110 6
= 3 51
imp 112 6
all 113
imp 114 6
+ 57 0
= 56 116
imp 117 6
all 118
imp 119 6
imp 120 6
imp 115 121
imp 122 6
= 12 34
imp 124 6
all 125
imp 126 6
+ 40 10
= 39 128
imp 129 6
all 130
imp 131 6
imp 132 6
imp 127 133
imp 134 6
imp 135 79
imp 136 6
imp 137 6
imp 123 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
imp 111 146
imp 9 147
all 148
all 149
v n6
* 1 151
s 152
= 12 153
imp 154 6
all 155
imp 156 6
v n7
* 2 153
+ 159 10
= 158 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 157 165
imp 166 6
v n12
* 31 168
s 169
= 3 170
imp 171 6
all 172
imp 173 6
v n13
* 2 170
+ 176 0
= 175 177
imp 178 6
all 179
imp 180 6
imp 181 6
imp 174 182
imp 183 6
* 31 13
s 185
= 12 186
imp 187 6
all 188
imp 189 6
* 2 186
+ 191 10
= 20 192
imp 193 6
all 194
imp 195 6
imp 196 6
imp 190 197
imp 198 6
imp 199 79
imp 200 6
imp 201 6
imp 184 202
imp 203 6
imp 204 6
all 205
imp 206 6
imp 207 6
all 208
imp 209 6
imp 167 210
imp 9 211
all 212
all 213
* 1 30
s 215
= 12 216
imp 217 6
all 218
imp 219 6
v n5
* 2 216
+ 222 10
= 221 223
imp 224 6
all 225
imp 226 6
imp 227 6
imp 220 228
imp 229 6
= 3 186
imp 231 6
all 232
imp 233 6
+ 191 0
= 20 235
imp 236 6
all 237
imp 238 6
imp 239 6
imp 234 240
imp 241 6
= 12 170
imp 243 6
all 244
imp 245 6
+ 176 10
= 175 247
imp 248 6
all 249
imp 250 6
imp 251 6
imp 246 252
imp 253 6
imp 254 79
imp 255 6
imp 256 6
imp 242 257
imp 258 6
imp 259 6
all 260
imp 261 6
imp 262 6
all 263
imp 264 6
imp 230 265
imp 9 266
all 267
all 268
s 221
+ 270 2
= 271 151
imp 272 6
all 273
imp 274 6
+ 31 2
* 270 39
s 277
= 276 278
imp 279 6
all 280
imp 281 6
v n18
* 2 278
+ 284 30
= 283 285
imp 286 6
all 287
imp 288 6
imp 289 6
imp 282 290
imp 291 6
s 4
+ 293 2
* 270 56
s 295
= 294 296
imp 297 6
all 298
imp 299 6
* 2 296
+ 301 4
= 32 302
imp 303 6
all 304
imp 305 6
imp 306 6
imp 300 307
imp 308 6
* 270 102
s 310
= 3 311
imp 312 6
all 313
imp 314 6
* 2 311
+ 316 0
= 13 317
imp 318 6
all 319
imp 320 6
imp 321 6
imp 315 322
imp 323 6
* 270 158
s 325
= 12 326
imp 327 6
all 328
imp 329 6
* 2 326
+ 331 10
= 95 332
imp 333 6
all 334
imp 335 6
imp 336 6
imp 330 337
imp 338 6
= 10 4
= 2 0
imp 341 6
imp 340 342
imp 343 6
imp 339 344
imp 324 345
imp 309 346
imp 292 347
imp 275 348
all 349
all 350
all 351
all 352
all 353
imp 269 354
imp 214 355
imp 150 356
imp 94 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
all 369
all 370"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulDoubleSignCellsLinked.target = (.imp FaulOddSwapEntry1Linked.target (.imp FaulOddSwapEntry0Linked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulOddSwapEntry1Linked.target (.imp FaulOddSwapEntry0Linked.target fullTarget)) := terminalExact ▸ FaulDoubleSignCellsLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulOddSwapEntry1Linked.target)
    FaulOddSwapEntry1Linked.paProof.2.1 h0 FaulOddSwapEntry1Linked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := FaulOddSwapEntry0Linked.target)
    FaulOddSwapEntry0Linked.paProof.2.1 h1 FaulOddSwapEntry0Linked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulDoubleSignCellsFormal
#print axioms Peanlib.FaulDoubleSignCellsFormal.fullTargetExact
#print axioms Peanlib.FaulDoubleSignCellsFormal.fullDerivation
#print axioms Peanlib.FaulDoubleSignCellsFormal.fullPA
#print axioms Peanlib.FaulDoubleSignCellsFormal.exportedNegative
