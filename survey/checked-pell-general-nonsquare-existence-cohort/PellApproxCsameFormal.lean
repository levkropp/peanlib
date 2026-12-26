import Replay
import PellApproxCsameLinked
import PellApproxCmonoFormal
import PellApproxCcollisionFormal
import PellApproxLinjFormal
namespace Peanlib.PellApproxCsameFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (PellApproxCsameLinked.target)))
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
s 14
s 34
v n7
* 35 36
+ 37 14
* 38 38
* 38 39
* 38 40
s 41
= 33 42
imp 43 6
all 44
imp 45 6
s 16
+ 47 2
v n3
* 32 49
s 50
= 48 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 16
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 16 34
s 66
+ 67 2
s 32
* 69 49
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 46 85
all 86
all 87
s 49
+ 89 2
v n5
* 35 91
+ 92 14
* 93 93
* 93 94
* 93 95
s 96
s 97
* 98 16
s 99
= 90 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 49
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 88 114
imp 115 6
imp 116 6
imp 31 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 33 91
imp 126 6
all 127
imp 128 6
s 35
+ 37 130
* 16 131
s 132
+ 133 2
= 134 71
imp 135 6
all 136
imp 137 6
+ 76 132
= 56 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 138 144
imp 145 6
imp 65 146
imp 129 147
all 148
all 149
s 56
+ 151 2
* 89 16
s 153
= 152 154
imp 155 6
all 156
imp 157 6
* 2 154
+ 159 56
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 158 165
imp 166 6
imp 167 6
imp 150 168
imp 169 6
imp 170 6
imp 31 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
imp 125 180
imp 181 6
imp 182 6
all 183
imp 184 6
v n11
s 186
+ 187 2
v n9
= 188 189
imp 190 6
all 191
imp 192 6
+ 186 2
v n13
= 194 195
imp 196 6
all 197
imp 198 6
+ 189 2
= 200 195
imp 201 6
all 202
imp 203 6
v n12
+ 205 2
v n14
* 207 186
= 206 208
imp 209 6
all 210
imp 211 6
v n10
+ 213 2
* 207 189
= 214 215
imp 216 6
all 217
imp 218 6
v n6
* 36 220
= 221 0
* 186 186
+ 223 220
* 213 213
* 195 225
+ 226 36
= 224 227
v n8
+ 229 36
= 3 230
imp 231 6
all 232
imp 233 6
s 230
+ 235 2
* 35 207
+ 237 14
= 236 238
imp 239 6
all 240
imp 241 6
imp 242 6
imp 234 243
imp 244 6
imp 245 6
imp 228 246
imp 247 6
imp 248 6
imp 222 249
imp 250 6
* 189 189
+ 252 220
* 229 229
* 195 254
+ 255 36
= 253 256
imp 257 246
imp 258 6
imp 259 6
imp 222 260
imp 261 6
s 220
+ 263 2
= 264 230
imp 265 6
all 266
imp 267 6
+ 36 220
* 269 49
+ 270 91
= 271 186
imp 272 6
imp 268 273
imp 274 6
s 91
+ 276 2
= 277 230
imp 278 6
all 279
imp 280 6
* 269 4
+ 282 56
= 283 213
imp 284 6
imp 281 285
imp 286 6
* 269 16
+ 288 91
= 289 189
imp 290 6
imp 268 291
imp 292 6
* 269 2
+ 294 56
= 295 229
imp 296 6
imp 281 297
imp 298 6
imp 299 6
imp 293 300
imp 301 6
imp 302 6
imp 287 303
imp 304 6
imp 305 6
imp 275 306
imp 307 6
imp 308 6
imp 262 309
imp 310 6
imp 311 6
imp 251 312
imp 313 6
imp 314 6
imp 219 315
imp 316 6
imp 317 6
imp 212 318
imp 319 6
imp 320 6
imp 204 321
imp 322 6
imp 323 6
imp 199 324
imp 325 6
imp 326 6
imp 193 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 6
all 345
imp 346 6
imp 347 6
all 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
imp 362 6
all 363
imp 364 6
imp 185 365
imp 13 366
imp 9 367
all 368
all 369"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxCsameLinked.target = (.imp Peanlib.PellApproxCmonoFormal.fullTarget (.imp Peanlib.PellApproxCcollisionFormal.fullTarget (.imp Peanlib.PellApproxLinjFormal.fullTarget fullTarget))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxCmonoFormal.fullTarget (.imp Peanlib.PellApproxCcollisionFormal.fullTarget (.imp Peanlib.PellApproxLinjFormal.fullTarget fullTarget))) := terminalExact ▸ PellApproxCsameLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxCmonoFormal.fullTarget)
    Peanlib.PellApproxCmonoFormal.fullPA.2.1 h0 Peanlib.PellApproxCmonoFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellApproxCcollisionFormal.fullTarget)
    Peanlib.PellApproxCcollisionFormal.fullPA.2.1 h1 Peanlib.PellApproxCcollisionFormal.fullDerivation
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellApproxLinjFormal.fullTarget)
    Peanlib.PellApproxLinjFormal.fullPA.2.1 h2 Peanlib.PellApproxLinjFormal.fullDerivation
  exact h3
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxCsameFormal
#print axioms Peanlib.PellApproxCsameFormal.fullTargetExact
#print axioms Peanlib.PellApproxCsameFormal.fullDerivation
#print axioms Peanlib.PellApproxCsameFormal.fullPA
#print axioms Peanlib.PellApproxCsameFormal.exportedNegative
