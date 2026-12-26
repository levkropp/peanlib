import Replay
import PellApproxCmonoLinked
import PellApproxIstrictLinked
import PellApproxIuniqueLinked
namespace Peanlib.PellApproxCmonoFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellApproxCmonoLinked.target))
def expectedFullTarget : Form :=
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
v n1
* 10 13
s 14
= 12 15
imp 16 5
all 17
imp 18 5
v n2
* 1 15
+ 21 10
= 20 22
imp 23 5
all 24
imp 25 5
imp 26 5
imp 19 27
imp 28 5
s 20
+ 30 1
v n9
= 31 32
imp 33 5
all 34
imp 35 5
s 13
+ 37 1
* 30 3
s 39
= 38 40
imp 41 5
all 42
imp 43 5
* 1 40
+ 45 13
= 0 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 44 51
imp 52 5
s 11
* 13 54
s 55
+ 56 1
s 30
* 58 3
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 55
= 0 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
imp 53 73
imp 36 74
all 75
all 76
s 3
+ 78 1
v n7
s 80
* 81 13
s 82
= 79 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 3
= 20 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 96 5
imp 77 97
imp 98 5
imp 99 5
imp 29 100
imp 101 5
imp 102 5
all 103
imp 104 5
imp 105 5
all 106
imp 107 5
v n5
= 31 109
imp 110 5
all 111
imp 112 5
s 54
v n10
* 114 115
s 114
+ 116 117
* 13 118
s 119
+ 120 1
= 121 60
imp 122 5
all 123
imp 124 5
+ 65 119
= 0 126
imp 127 5
all 128
imp 129 5
imp 130 5
imp 125 131
imp 132 5
imp 53 133
imp 113 134
all 135
all 136
s 109
+ 138 1
* 78 13
s 140
= 139 141
imp 142 5
all 143
imp 144 5
* 1 141
+ 146 109
= 20 147
imp 148 5
all 149
imp 150 5
imp 151 5
imp 145 152
imp 153 5
imp 154 5
imp 137 155
imp 156 5
imp 157 5
imp 29 158
imp 159 5
imp 160 5
all 161
imp 162 5
imp 163 5
all 164
imp 165 5
imp 166 5
imp 108 167
imp 168 5
imp 169 5
all 170
imp 171 5
v n8
= 31 173
imp 174 5
all 175
imp 176 5
imp 177 74
all 178
all 179
v n6
s 181
* 182 13
s 183
= 79 184
imp 185 5
all 186
imp 187 5
* 1 184
+ 189 3
= 20 190
imp 191 5
all 192
imp 193 5
imp 194 5
imp 188 195
imp 196 5
imp 197 5
imp 180 198
imp 199 5
imp 200 5
imp 29 201
imp 202 5
imp 203 5
all 204
imp 205 5
imp 206 5
all 207
imp 208 5
s 0
+ 210 1
= 211 141
imp 212 5
all 213
imp 214 5
+ 146 0
= 20 216
imp 217 5
all 218
imp 219 5
imp 220 5
imp 215 221
imp 222 5
imp 223 5
imp 137 224
imp 225 5
imp 226 5
imp 29 227
imp 228 5
imp 229 5
all 230
imp 231 5
imp 232 5
all 233
imp 234 5
imp 235 5
imp 209 236
imp 237 5
imp 238 5
all 239
imp 240 5
+ 20 1
= 242 13
imp 243 5
all 244
imp 245 5
imp 241 246
imp 172 247
imp 8 248
all 249
all 250
all 251
all 252
all 253"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxCmonoLinked.target = (.imp PellApproxIstrictLinked.target (.imp PellApproxIuniqueLinked.target fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellApproxIstrictLinked.target (.imp PellApproxIuniqueLinked.target fullTarget)) := terminalExact ▸ PellApproxCmonoLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellApproxIstrictLinked.target)
    PellApproxIstrictLinked.paProof.2.1 h0 PellApproxIstrictLinked.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := PellApproxIuniqueLinked.target)
    PellApproxIuniqueLinked.paProof.2.1 h1 PellApproxIuniqueLinked.paProof.2.2
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxCmonoFormal
#print axioms Peanlib.PellApproxCmonoFormal.fullTargetExact
#print axioms Peanlib.PellApproxCmonoFormal.fullDerivation
#print axioms Peanlib.PellApproxCmonoFormal.fullPA
#print axioms Peanlib.PellApproxCmonoFormal.exportedNegative
