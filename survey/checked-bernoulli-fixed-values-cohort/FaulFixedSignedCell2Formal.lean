import Replay
import FaulFixedSignedCell2Linked
import FaulOddSwapEntry0Linked
namespace Peanlib.FaulFixedSignedCell2Formal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (FaulFixedSignedCell2Linked.target)
def expectedFullTarget : Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
s 8
= 3 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 2
v n9
* 1 18
s 19
= 17 20
imp 21 11
all 22
imp 23 11
v n10
* 2 20
+ 26 15
= 25 27
imp 28 11
all 29
imp 30 11
imp 31 11
imp 24 32
imp 33 11
v n4
s 35
v n15
* 36 37
s 38
= 3 39
imp 40 11
all 41
imp 42 11
v n16
* 2 39
+ 45 0
= 44 46
imp 47 11
all 48
imp 49 11
imp 50 11
imp 43 51
imp 52 11
v n13
* 36 54
s 55
= 17 56
imp 57 11
all 58
imp 59 11
v n14
* 2 56
+ 62 15
= 61 63
imp 64 11
all 65
imp 66 11
imp 67 11
imp 60 68
imp 69 11
+ 2 2
= 35 71
imp 72 11
all 73
imp 74 11
= 0 15
imp 75 76
imp 75 11
= 0 2
imp 78 79
imp 80 11
imp 77 81
imp 82 11
imp 83 11
imp 70 84
imp 85 11
imp 86 11
imp 53 87
imp 88 11
imp 89 11
all 90
imp 91 11
imp 92 11
all 93
imp 94 11
imp 34 95
imp 14 96
all 97
all 98
v n7
* 1 100
s 101
= 17 102
imp 103 11
all 104
imp 105 11
v n8
* 2 102
+ 108 15
= 107 109
imp 110 11
all 111
imp 112 11
imp 113 11
imp 106 114
imp 115 11
= 3 56
imp 117 11
all 118
imp 119 11
+ 62 0
= 61 121
imp 122 11
all 123
imp 124 11
imp 125 11
imp 120 126
imp 127 11
= 17 39
imp 129 11
all 130
imp 131 11
+ 45 15
= 44 133
imp 134 11
all 135
imp 136 11
imp 137 11
imp 132 138
imp 139 11
imp 140 84
imp 141 11
imp 142 11
imp 128 143
imp 144 11
imp 145 11
all 146
imp 147 11
imp 148 11
all 149
imp 150 11
imp 116 151
imp 14 152
all 153
all 154
+ 36 2
v n11
* 7 157
s 158
= 156 159
imp 160 11
all 161
imp 162 11
v n12
* 2 159
+ 165 35
= 164 166
imp 167 11
all 168
imp 169 11
imp 170 11
imp 163 171
imp 172 11
v n3
s 174
+ 175 2
* 7 18
s 177
= 176 178
imp 179 11
all 180
imp 181 11
* 2 178
+ 183 174
= 25 184
imp 185 11
all 186
imp 187 11
imp 188 11
imp 182 189
imp 190 11
* 7 100
s 192
= 3 193
imp 194 11
all 195
imp 196 11
* 2 193
+ 198 0
= 107 199
imp 200 11
all 201
imp 202 11
imp 203 11
imp 197 204
imp 205 11
v n5
* 7 207
s 208
= 17 209
imp 210 11
all 211
imp 212 11
v n6
* 2 209
+ 215 15
= 214 216
imp 217 11
all 218
imp 219 11
imp 220 11
imp 213 221
imp 222 11
s 9
* 224 174
* 224 0
+ 226 164
= 225 227
* 224 15
* 224 2
+ 230 164
= 229 231
imp 228 232
imp 223 233
imp 206 234
imp 191 235
imp 173 236
imp 155 237
imp 99 238
all 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : FaulFixedSignedCell2Linked.target = (.imp FaulOddSwapEntry0Linked.target fullTarget) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp FaulOddSwapEntry0Linked.target fullTarget) := terminalExact ▸ FaulFixedSignedCell2Linked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := FaulOddSwapEntry0Linked.target)
    FaulOddSwapEntry0Linked.paProof.2.1 h0 FaulOddSwapEntry0Linked.paProof.2.2
  exact h1
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.FaulFixedSignedCell2Formal
#print axioms Peanlib.FaulFixedSignedCell2Formal.fullTargetExact
#print axioms Peanlib.FaulFixedSignedCell2Formal.fullDerivation
#print axioms Peanlib.FaulFixedSignedCell2Formal.fullPA
#print axioms Peanlib.FaulFixedSignedCell2Formal.exportedNegative
