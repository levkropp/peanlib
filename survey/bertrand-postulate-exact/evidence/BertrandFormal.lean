import BertrandTrace
import BertrandSupport
import Replay
import BertrandPrimorial
import BertrandNumBound
import BertrandCase32
import BertrandCase33
import BertrandCaseMid
import BertrandCaseBig
import BertrandMain
import BertrandWindow
import BertrandLower
import BertrandTerminal
open Peanis
namespace BertrandFormal
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

noncomputable def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
noncomputable def discharge (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n

noncomputable def case32Target : Form := discharge 1 BertrandCase32.target
theorem case32Derivation : Derives .pa [] case32Target :=
  Derives.app (by rfl) (BertrandCase32.paProof.2.2) (BertrandNumBound.paProof.2.2)
noncomputable def mainTarget : Form := discharge 4 BertrandMain.target
theorem mainDerivation : Derives .pa [] mainTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (BertrandMain.paProof.2.2) (case32Derivation)) (BertrandCase33.paProof.2.2)) (BertrandCaseMid.paProof.2.2)) (BertrandCaseBig.paProof.2.2)
def expectedMainTarget : Form :=
  peanis_table% "z
s 0
s 1
* 2 1
+ 3 0
* 2 4
+ 5 0
* 2 6
+ 7 0
* 2 8
+ 9 0
* 2 10
+ 11 0
* 2 12
+ 13 0
* 2 14
+ 15 0
* 2 16
+ 17 0
* 2 18
+ 19 0
v n0
+ 20 21
v n6
= 22 23
bot
imp 24 25
all 26
imp 27 25
v n5
* 29 29
+ 30 21
* 2 23
= 31 32
imp 33 25
all 34
imp 35 25
s 32
+ 37 21
s 29
* 39 39
= 38 40
imp 41 25
all 42
imp 43 25
imp 44 25
imp 36 45
imp 46 25
s 2
= 48 0
v n3
= 50 0
imp 49 51
+ 1 21
= 53 48
imp 54 25
all 55
imp 56 25
v n1
s 58
+ 59 21
= 60 48
imp 61 25
all 62
imp 63 25
v n4
* 48 65
+ 66 21
= 67 32
imp 68 25
imp 64 69
imp 70 25
imp 71 25
all 72
imp 73 25
imp 57 74
imp 75 25
imp 52 76
imp 77 25
+ 2 21
* 1 58
s 80
= 79 81
imp 82 25
all 83
imp 84 25
v n2
* 21 81
+ 87 1
= 86 88
imp 89 25
all 90
imp 91 25
imp 92 25
imp 85 93
imp 94 25
s 86
+ 96 21
v n9
= 97 98
imp 99 25
all 100
imp 101 25
* 96 50
s 103
= 60 104
imp 105 25
all 106
imp 107 25
* 21 104
+ 109 58
= 65 110
imp 111 25
all 112
imp 113 25
imp 114 25
imp 108 115
imp 116 25
v n10
* 2 118
* 58 119
s 120
+ 121 21
s 96
* 123 50
s 124
= 122 125
imp 126 25
all 127
imp 128 25
* 21 125
+ 130 120
= 65 131
imp 132 25
all 133
imp 134 25
imp 135 25
imp 129 136
imp 137 25
imp 117 138
imp 102 139
all 140
all 141
+ 39 21
v n7
s 144
* 145 58
s 146
= 143 147
imp 148 25
all 149
imp 150 25
* 21 147
+ 152 29
= 86 153
imp 154 25
all 155
imp 156 25
imp 157 25
imp 151 158
imp 159 25
imp 160 25
imp 142 161
imp 162 25
imp 163 25
imp 95 164
imp 165 25
imp 166 25
all 167
imp 168 25
imp 169 25
all 170
imp 171 25
v n8
= 97 173
imp 174 25
all 175
imp 176 25
s 48
* 58 178
s 179
+ 180 21
= 181 125
imp 182 25
all 183
imp 184 25
+ 130 179
= 65 186
imp 187 25
all 188
imp 189 25
imp 190 25
imp 185 191
imp 192 25
imp 117 193
imp 177 194
all 195
all 196
s 65
+ 198 21
s 23
* 200 58
s 201
= 199 202
imp 203 25
all 204
imp 205 25
* 21 202
+ 207 65
= 86 208
imp 209 25
all 210
imp 211 25
imp 212 25
imp 206 213
imp 214 25
imp 215 25
imp 197 216
imp 217 25
imp 218 25
imp 95 219
imp 220 25
imp 221 25
all 222
imp 223 25
imp 224 25
all 225
imp 226 25
= 97 118
imp 228 25
all 229
imp 230 25
imp 231 194
all 232
all 233
s 50
+ 235 21
s 173
* 237 58
s 238
= 236 239
imp 240 25
all 241
imp 242 25
* 21 239
+ 244 50
= 86 245
imp 246 25
all 247
imp 248 25
imp 249 25
imp 243 250
imp 251 25
imp 252 25
imp 234 253
imp 254 25
imp 255 25
imp 95 256
imp 257 25
imp 258 25
all 259
imp 260 25
imp 261 25
all 262
imp 263 25
* 23 50
* 265 86
+ 266 21
= 267 58
imp 268 25
all 269
imp 270 25
imp 264 271
imp 227 272
imp 172 273
imp 78 274
imp 47 275
imp 28 276
all 277
all 278
all 279
all 280
all 281
all 282"
theorem mainTargetExact : mainTarget = expectedMainTarget := rfl
theorem mainNegative : (negative mainTarget).denote emptyEnv :=
  (negative_iff mainTarget emptyEnv).mp (sound mainDerivation emptyEnv (fun _ h => nomatch h))
noncomputable def fullTarget : Form := discharge 7 BertrandTerminal.target
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (Derives.app (by rfl) (BertrandTerminal.paProof.2.2) (BertrandTrace.paProof.2.2)) (BertrandSupport.paProof.2.2)) (Replay.paProof.2.2)) (BertrandPrimorial.paProof.2.2)) (mainDerivation)) (BertrandWindow.paProof.2.2)) (BertrandLower.paProof.2.2)
def expectedFullTarget : Form :=
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
v n1
= 7 8
imp 9 3
all 10
imp 11 3
* 8 0
v n2
= 13 14
imp 15 3
all 16
imp 17 3
= 0 5
imp 19 3
= 0 8
imp 20 21
imp 18 22
all 23
imp 24 3
imp 12 25
imp 26 3
s 14
+ 28 0
= 29 8
imp 30 3
all 31
imp 32 3
+ 8 0
* 6 14
= 34 35
imp 36 3
all 37
imp 38 3
imp 39 3
imp 33 40
imp 41 3
imp 42 3
imp 27 43
imp 44 3
imp 45 3
all 46
imp 47 3
imp 4 48
all 49"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨by decide, by decide, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ h => nomatch h))
end BertrandFormal
#print axioms BertrandFormal.case32Derivation
#print axioms BertrandFormal.mainDerivation
#print axioms BertrandFormal.mainTargetExact
#print axioms BertrandFormal.mainNegative
#print axioms BertrandFormal.fullDerivation
#print axioms BertrandFormal.fullTargetExact
#print axioms BertrandFormal.fullPA
#print axioms BertrandFormal.exportedNegative
