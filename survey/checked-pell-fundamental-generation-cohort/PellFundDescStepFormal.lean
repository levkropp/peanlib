import Replay
import PellFundDescStepLinked
import PellFundInverseBasicReplay
import PellFundInverseOrderReplay
import PellFundDescNormFormal
import PellFundDescLtFormal
import PellFundDescForwardFormal
namespace Peanlib.PellFundDescStepFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (implicationTail (implicationTail (implicationTail (PellFundDescStepLinked.target)))))
def expectedFullTarget : Form :=
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
s 54
+ 120 37
= 121 51
imp 122 40
all 123
imp 124 40
s 50
+ 126 37
= 127 10
imp 128 40
all 129
imp 130 40
+ 54 37
= 132 51
imp 133 40
all 134
imp 135 40
s 90
+ 137 37
+ 1 5
= 138 139
imp 140 40
all 141
imp 142 40
* 50 87
v n10
* 51 145
+ 144 146
* 54 0
* 37 1
+ 148 149
* 65 150
* 37 0
* 54 1
+ 152 153
* 60 154
+ 151 155
+ 147 156
+ 157 6
* 51 87
* 50 145
+ 159 160
* 60 150
* 65 154
+ 162 163
+ 161 164
+ 165 5
= 158 166
* 50 0
* 51 1
+ 168 169
* 54 87
* 37 145
+ 171 172
+ 170 173
+ 174 10
* 51 0
* 50 1
+ 176 177
* 37 87
* 54 145
+ 179 180
+ 178 181
+ 182 9
= 175 183
imp 184 40
imp 12 185
imp 186 40
imp 187 40
imp 167 188
imp 189 40
imp 190 40
imp 8 191
imp 192 40
imp 193 40
imp 143 194
imp 195 40
imp 196 40
imp 136 197
imp 198 40
imp 199 40
imp 131 200
imp 201 40
imp 202 40
imp 79 203
imp 204 40
imp 205 40
imp 56 206
imp 207 40
imp 208 40
imp 53 209
imp 210 40
imp 211 40
all 212
imp 213 40
imp 214 40
all 215
imp 216 40
imp 217 40
all 218
imp 219 40
imp 220 40
all 221
imp 222 40
imp 125 223
imp 86 224
imp 119 225
imp 56 226
imp 53 227
imp 108 228
imp 34 229
imp 12 230
imp 8 231
imp 4 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
all 241
all 242"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellFundDescStepLinked.target = (.imp PellFundInverseBasicReplay.target (.imp PellFundInverseOrderReplay.target (.imp Peanlib.PellFundDescNormFormal.fullTarget (.imp Peanlib.PellFundDescLtFormal.fullTarget (.imp Peanlib.PellFundDescForwardFormal.fullTarget fullTarget))))) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp PellFundInverseBasicReplay.target (.imp PellFundInverseOrderReplay.target (.imp Peanlib.PellFundDescNormFormal.fullTarget (.imp Peanlib.PellFundDescLtFormal.fullTarget (.imp Peanlib.PellFundDescForwardFormal.fullTarget fullTarget))))) := terminalExact ▸ PellFundDescStepLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := PellFundInverseBasicReplay.target)
    PellFundInverseBasicReplay.paProof.2.1 h0 PellFundInverseBasicReplay.paProof.2.2
  have h2 := Derives.app (m := .pa) (a := PellFundInverseOrderReplay.target)
    PellFundInverseOrderReplay.paProof.2.1 h1 PellFundInverseOrderReplay.paProof.2.2
  have h3 := Derives.app (m := .pa) (a := Peanlib.PellFundDescNormFormal.fullTarget)
    Peanlib.PellFundDescNormFormal.fullPA.2.1 h2 Peanlib.PellFundDescNormFormal.fullDerivation
  have h4 := Derives.app (m := .pa) (a := Peanlib.PellFundDescLtFormal.fullTarget)
    Peanlib.PellFundDescLtFormal.fullPA.2.1 h3 Peanlib.PellFundDescLtFormal.fullDerivation
  have h5 := Derives.app (m := .pa) (a := Peanlib.PellFundDescForwardFormal.fullTarget)
    Peanlib.PellFundDescForwardFormal.fullPA.2.1 h4 Peanlib.PellFundDescForwardFormal.fullDerivation
  exact h5
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellFundDescStepFormal
#print axioms Peanlib.PellFundDescStepFormal.fullTargetExact
#print axioms Peanlib.PellFundDescStepFormal.fullDerivation
#print axioms Peanlib.PellFundDescStepFormal.fullPA
#print axioms Peanlib.PellFundDescStepFormal.exportedNegative
