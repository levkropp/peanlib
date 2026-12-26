import Replay
import PellApproxFinalLinked
import PellApproxCsameFormal
import PellApproxQsolutionFormal
namespace Peanlib.PellApproxFinalFormal
open Peanis
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def implicationTail (f : Form) : Form :=
  Form.casesOn f .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b => b)
    (fun _ => .bot) (fun _ => .bot)
def fullTarget : Form := implicationTail (implicationTail (PellApproxFinalLinked.target))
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
+ 4 2
* 56 56
* 14 56
+ 187 188
+ 189 14
* 49 49
* 190 191
= 186 192
imp 193 6
all 194
imp 195 6
+ 16 2
= 197 192
imp 198 6
all 199
imp 200 6
= 3 16
imp 202 6
all 203
imp 204 6
* 16 16
* 49 10
+ 207 1
= 206 208
imp 209 6
imp 205 210
imp 211 6
imp 212 6
imp 201 213
imp 214 6
imp 215 6
imp 196 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 185 224
imp 13 225
imp 9 226
all 227
all 228"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem terminalExact : PellApproxFinalLinked.target = (.imp Peanlib.PellApproxCsameFormal.fullTarget (.imp Peanlib.PellApproxQsolutionFormal.fullTarget fullTarget)) := rfl
theorem fullDerivation : Derives .pa [] fullTarget := by
  have h0 : Derives .pa [] (.imp Peanlib.PellApproxCsameFormal.fullTarget (.imp Peanlib.PellApproxQsolutionFormal.fullTarget fullTarget)) := terminalExact ▸ PellApproxFinalLinked.paProof.2.2
  have h1 := Derives.app (m := .pa) (a := Peanlib.PellApproxCsameFormal.fullTarget)
    Peanlib.PellApproxCsameFormal.fullPA.2.1 h0 Peanlib.PellApproxCsameFormal.fullDerivation
  have h2 := Derives.app (m := .pa) (a := Peanlib.PellApproxQsolutionFormal.fullTarget)
    Peanlib.PellApproxQsolutionFormal.fullPA.2.1 h1 Peanlib.PellApproxQsolutionFormal.fullDerivation
  exact h2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget :=
  ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (by
    intro a ha
    cases ha))
end Peanlib.PellApproxFinalFormal
#print axioms Peanlib.PellApproxFinalFormal.fullTargetExact
#print axioms Peanlib.PellApproxFinalFormal.fullDerivation
#print axioms Peanlib.PellApproxFinalFormal.fullPA
#print axioms Peanlib.PellApproxFinalFormal.exportedNegative
