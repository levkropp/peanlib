import Replay
import PellNaturalLinked
namespace Peanlib.PellSpecialSignedFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail Replay.target
def expectedFullTarget : Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n5
* 11 11
v n4
+ 13 1
= 12 14
v n3
v n2
* 16 17
= 18 0
v n1
* 20 3
= 21 0
= 17 0
imp 23 7
= 3 0
imp 24 25
* 1 16
* 27 16
+ 28 3
* 11 17
* 30 17
= 29 31
imp 32 7
all 33
imp 34 7
imp 24 35
imp 25 7
* 11 20
* 38 20
+ 39 3
* 1 13
* 41 13
= 40 42
imp 43 7
all 44
imp 45 7
imp 37 46
imp 47 7
imp 36 48
imp 49 7
imp 50 7
imp 26 51
imp 52 7
s 16
* 54 54
* 17 17
+ 55 56
* 3 20
+ 21 58
* 13 59
+ 57 60
* 54 17
* 17 54
+ 62 63
* 20 20
* 3 3
+ 65 66
* 13 67
+ 68 1
+ 64 69
= 61 70
s 27
= 4 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 1
= 13 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
+ 1 3
* 1 20
s 87
= 86 88
imp 89 7
all 90
imp 91 7
* 3 88
+ 93 0
= 17 94
imp 95 7
all 96
imp 97 7
imp 98 7
imp 92 99
imp 100 7
+ 54 3
v n8
= 102 103
imp 104 7
all 105
imp 106 7
s 17
+ 108 3
* 54 5
s 110
= 109 111
imp 112 7
all 113
imp 114 7
v n7
* 3 111
+ 117 17
= 116 118
imp 119 7
all 120
imp 121 7
imp 122 7
imp 115 123
imp 124 7
s 20
+ 126 3
* 54 13
s 128
= 127 129
imp 130 7
all 131
imp 132 7
* 3 129
+ 134 20
= 11 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 133 140
imp 141 7
v n14
* 17 143
v n13
* 145 20
+ 144 146
s 147
+ 148 3
s 54
* 150 5
s 151
= 149 152
imp 153 7
all 154
imp 155 7
* 3 152
+ 157 147
= 116 158
imp 159 7
all 160
imp 161 7
imp 162 7
imp 156 163
imp 164 7
* 20 143
+ 17 166
s 167
+ 168 3
* 150 13
s 170
= 169 171
imp 172 7
all 173
imp 174 7
* 3 171
+ 176 167
= 11 177
imp 178 7
all 179
imp 180 7
imp 181 7
imp 175 182
imp 183 7
imp 184 7
imp 165 185
imp 186 7
imp 142 187
imp 125 188
imp 107 189
all 190
all 191
all 192
v n9
s 194
s 195
+ 196 3
s 11
* 198 16
s 199
= 197 200
imp 201 7
all 202
imp 203 7
* 3 200
+ 205 195
= 13 206
imp 207 7
all 208
imp 209 7
imp 210 7
imp 204 211
imp 212 7
s 116
+ 214 3
* 198 20
s 216
= 215 217
imp 218 7
all 219
imp 220 7
* 3 217
+ 222 116
= 17 223
imp 224 7
all 225
imp 226 7
imp 227 7
imp 221 228
imp 229 7
imp 230 7
imp 213 231
imp 232 7
imp 233 7
imp 193 234
imp 235 7
imp 236 7
imp 101 237
imp 238 7
imp 239 7
imp 85 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
imp 248 7
all 249
imp 250 7
imp 251 7
all 252
imp 253 7
imp 254 7
all 255
imp 256 7
imp 257 7
imp 25 258
imp 259 7
imp 260 7
imp 23 261
imp 262 7
imp 71 263
imp 53 264
imp 22 265
imp 19 266
imp 15 267
imp 10 268
all 269
all 270
all 271
all 272
all 273
all 274"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : Replay.target = (.imp PellNaturalLinked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellNaturalLinked.target fullTarget) := terminalExact ▸ Replay.paProof.2.2
  exact Derives.app (m := .pa) (a := PellNaturalLinked.target) PellNaturalLinked.paProof.2.1 h0 PellNaturalLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellSpecialSignedFormal
#print axioms Peanlib.PellSpecialSignedFormal.fullTargetExact
#print axioms Peanlib.PellSpecialSignedFormal.fullDerivation
#print axioms Peanlib.PellSpecialSignedFormal.fullPA
#print axioms Peanlib.PellSpecialSignedFormal.exportedNegative
