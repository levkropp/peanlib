import LLStrictHalfLinked
import LLStrictOrderLinked
import LLStrictOrderProjectionLinked
import LLStrictCardLinked
namespace Peanlib.LucasStrictOrderFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody (implicationBody Replay.target))
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n10
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n7
s 72
+ 73 3
v n8
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
s 25
s 104
= 24 105
imp 106 9
all 107
imp 108 9
imp 109 68
all 110
all 111
v n6
s 113
+ 114 3
s 76
s 116
* 117 5
s 118
= 115 119
imp 120 9
all 121
imp 122 9
* 3 119
+ 124 113
= 13 125
imp 126 9
all 127
imp 128 9
imp 129 9
imp 123 130
imp 131 9
imp 132 9
imp 112 133
imp 134 9
imp 135 9
imp 22 136
imp 137 9
imp 138 9
all 139
imp 140 9
imp 141 9
all 142
imp 143 9
+ 13 1
= 145 32
= 4 32
imp 147 9
all 148
imp 149 9
+ 2 5
= 151 13
imp 150 152
+ 32 3
= 154 2
imp 155 9
all 156
imp 157 9
= 5 0
imp 158 159
imp 160 9
imp 153 161
imp 162 9
v n5
= 164 0
s 2
s 166
= 13 167
imp 165 168
+ 1 3
= 170 113
imp 171 9
all 172
imp 173 9
s 32
+ 175 3
= 176 113
imp 177 9
all 178
imp 179 9
* 113 3
+ 181 32
= 182 167
imp 183 9
all 184
imp 185 9
imp 186 9
imp 180 187
imp 188 9
imp 174 189
imp 190 9
imp 169 191
imp 192 9
= 176 7
imp 194 9
all 195
imp 196 9
+ 14 32
= 13 198
imp 199 9
all 200
imp 201 9
imp 202 9
imp 197 203
imp 204 9
v n11
= 24 206
imp 207 9
all 208
imp 209 9
= 75 0
* 5 5
+ 212 72
= 3 213
imp 211 214
v n9
= 170 216
imp 217 9
all 218
imp 219 9
= 31 216
imp 221 9
all 222
imp 223 9
* 216 3
+ 225 5
* 13 13
+ 227 75
= 226 228
imp 229 9
all 230
imp 231 9
imp 232 9
imp 224 233
imp 234 9
imp 220 235
imp 236 9
imp 215 237
imp 238 9
s 175
* 240 39
s 241
= 31 242
imp 243 9
all 244
imp 245 9
* 3 242
+ 247 5
= 164 248
imp 249 9
all 250
imp 251 9
imp 252 9
imp 246 253
imp 254 9
imp 255 9
imp 239 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 48 261
imp 210 262
all 263
all 264
s 216
* 266 5
s 267
= 170 268
imp 269 9
all 270
imp 271 9
* 3 268
+ 273 0
= 13 274
imp 275 9
all 276
imp 277 9
imp 278 9
imp 272 279
imp 280 9
imp 281 9
imp 265 282
imp 283 9
imp 284 9
imp 205 285
imp 286 9
imp 287 9
imp 193 288
imp 289 9
imp 290 9
all 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
= 4 5
imp 300 9
all 301
imp 302 9
* 5 3
= 304 13
imp 305 9
all 306
imp 307 9
= 3 1
imp 309 9
= 3 5
imp 310 311
imp 308 312
all 313
imp 314 9
imp 303 315
imp 316 9
= 304 32
imp 318 9
all 319
imp 320 9
s 39
+ 322 3
= 323 212
imp 324 9
all 325
imp 326 9
imp 321 327
imp 317 328
imp 299 329
imp 163 330
imp 146 331
imp 144 332
imp 103 333
all 334
all 335
all 336
all 337
all 338
all 339"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl Replay.paProof.2.2 LLStrictHalfLinked.paProof.2.2)
    (Derives.app rfl LLStrictOrderProjectionLinked.paProof.2.2 LLStrictOrderLinked.paProof.2.2)) LLStrictCardLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasStrictOrderFormal
#print axioms Peanlib.LucasStrictOrderFormal.fullTargetExact
#print axioms Peanlib.LucasStrictOrderFormal.fullDerivation
#print axioms Peanlib.LucasStrictOrderFormal.fullPA
#print axioms Peanlib.LucasStrictOrderFormal.exportedNegative
