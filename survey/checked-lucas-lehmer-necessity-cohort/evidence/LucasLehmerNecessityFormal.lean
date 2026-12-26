import QuadraticFormalLinks
import QRFormalLinks
import QRTwoFormalLinks
import LLNecGeneralLinked
import LLNecPowerRelationsLinked
import LLNecShapesLinked
import LLNecEulerLinked
import LLNecBinomialLinked
import LLNecFrobeniusLinked
import LLNecTraceBridgeLinked
import LLNecOldPowerLinked
import LLNecOldLucasLinked
import LLNecTerminalLinked
namespace Peanlib.LucasLehmerNecessityFormal
open Peanis
noncomputable section
set_option maxHeartbeats 768000000
set_option maxRecDepth 65536
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody (implicationBody (implicationBody (implicationBody (implicationBody (implicationBody (implicationBody (implicationBody (LLNecTerminalLinked.target))))))))
def expectedFullTarget : Form := peanis_table% "z
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 2 14
+ 20 1
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 2
v n10
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
v n3
* 29 38
s 39
= 37 40
imp 41 6
all 42
imp 43 6
v n4
* 2 40
+ 46 12
= 45 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 44 52
imp 53 6
* 12 10
s 55
+ 56 2
s 29
* 58 38
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 45 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 54 73
imp 35 74
all 75
all 76
v n7
s 78
+ 79 2
v n8
s 81
* 82 12
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 78
= 19 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 77 98
imp 99 6
imp 100 6
imp 28 101
imp 102 6
imp 103 6
all 104
imp 105 6
imp 106 6
all 107
imp 108 6
s 31
s 110
= 30 111
imp 112 6
all 113
imp 114 6
imp 115 74
all 116
all 117
s 4
+ 119 2
s 82
s 121
* 122 12
s 123
= 120 124
imp 125 6
all 126
imp 127 6
* 2 124
+ 129 4
= 19 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 128 135
imp 136 6
imp 137 6
imp 118 138
imp 139 6
imp 140 6
imp 28 141
imp 142 6
imp 143 6
all 144
imp 145 6
imp 146 6
all 147
imp 148 6
+ 19 1
= 150 38
= 11 38
imp 152 6
all 153
imp 154 6
+ 10 12
= 156 19
imp 155 157
+ 38 2
= 159 10
imp 160 6
all 161
imp 162 6
= 12 0
imp 163 164
imp 165 6
imp 158 166
imp 167 6
* 12 2
= 169 45
imp 170 6
all 171
imp 172 6
= 2 1
imp 174 6
= 2 38
imp 175 176
imp 173 177
all 178
imp 179 6
imp 155 180
imp 181 6
v n5
= 183 0
s 10
s 185
= 19 186
imp 184 187
s 38
+ 189 2
= 190 4
imp 191 6
all 192
imp 193 6
* 4 2
+ 195 38
= 196 186
imp 197 6
all 198
imp 199 6
imp 200 6
imp 194 201
imp 202 6
imp 9 203
imp 204 6
imp 188 205
imp 206 6
= 190 14
imp 208 6
all 209
imp 210 6
+ 20 38
= 19 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 211 217
imp 218 6
v n11
= 30 220
imp 221 6
all 222
imp 223 6
= 81 0
* 12 12
+ 226 78
= 2 227
imp 225 228
v n9
= 3 230
imp 231 6
all 232
imp 233 6
= 37 230
imp 235 6
all 236
imp 237 6
* 230 2
+ 239 12
* 19 19
+ 241 81
= 240 242
imp 243 6
all 244
imp 245 6
imp 246 6
imp 238 247
imp 248 6
imp 234 249
imp 250 6
imp 229 251
imp 252 6
s 189
* 254 45
s 255
= 37 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 12
= 183 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
imp 269 6
imp 253 270
imp 271 6
imp 272 6
all 273
imp 274 6
imp 54 275
imp 224 276
all 277
all 278
s 45
+ 280 2
s 230
* 282 12
s 283
= 281 284
imp 285 6
all 286
imp 287 6
* 2 284
+ 289 45
= 19 290
imp 291 6
all 292
imp 293 6
imp 294 6
imp 288 295
imp 296 6
imp 297 6
imp 279 298
imp 299 6
imp 300 6
imp 219 301
imp 302 6
imp 303 6
imp 207 304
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
= 2 0
imp 315 316
imp 182 317
imp 168 318
imp 151 319
imp 149 320
imp 109 321
imp 9 322
all 323
all 324
all 325
all 326
all 327
all 328"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
private theorem eulerBoth : Derives .pa [] (implicationBody (implicationBody (implicationBody LLNecEulerLinked.target))) :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl LLNecEulerLinked.paProof.2.2 Peanlib.QRLinks.fullDerivation)
    Peanlib.QRTwoLinks.fullDerivation) Peanlib.QuadraticLinks.fullDerivation
private theorem frobenius : Derives .pa [] (implicationBody LLNecFrobeniusLinked.target) :=
  Derives.app rfl LLNecFrobeniusLinked.paProof.2.2 LLNecBinomialLinked.paProof.2.2
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl LLNecTerminalLinked.paProof.2.2 LLNecGeneralLinked.paProof.2.2) LLNecPowerRelationsLinked.paProof.2.2) LLNecShapesLinked.paProof.2.2) eulerBoth) frobenius) LLNecTraceBridgeLinked.paProof.2.2) LLNecOldPowerLinked.paProof.2.2) LLNecOldLucasLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (Peanis.negative fullTarget).denote Peanis.emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.LucasLehmerNecessityFormal
#print axioms Peanlib.LucasLehmerNecessityFormal.fullTargetExact
#print axioms Peanlib.LucasLehmerNecessityFormal.fullDerivation
#print axioms Peanlib.LucasLehmerNecessityFormal.fullPA
#print axioms Peanlib.LucasLehmerNecessityFormal.exportedNegative
