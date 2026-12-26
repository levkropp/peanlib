import Replay
import FermatBaseLinked
namespace Peanlib.FermatFormal
open Peanis
noncomputable section
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
def implicationBody : Form → Form := Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot) (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def fullTarget : Form := implicationBody Replay.target

def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n4
= 4 11
imp 12 7
all 13
imp 14 7
v n1
* 16 3
= 17 5
imp 18 7
all 19
imp 20 7
= 3 1
imp 22 7
= 3 11
imp 23 24
imp 21 25
all 26
imp 27 7
imp 15 28
imp 29 7
* 1 16
s 31
= 4 32
imp 33 7
all 34
imp 35 7
v n2
* 3 32
+ 38 1
= 37 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 36 44
imp 45 7
s 37
+ 47 3
v n9
= 48 49
imp 50 7
all 51
imp 52 7
s 16
+ 54 3
v n3
* 47 56
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 16
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
* 16 2
s 72
+ 73 3
s 47
* 75 56
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 3 77
+ 82 72
= 11 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 71 90
imp 53 91
all 92
all 93
s 5
+ 95 3
v n7
s 97
* 98 16
s 99
= 96 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 5
= 37 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 94 114
imp 115 7
imp 116 7
imp 46 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
= 48 97
imp 126 7
all 127
imp 128 7
imp 129 91
all 130
all 131
s 11
+ 133 3
* 95 16
s 135
= 134 136
imp 137 7
all 138
imp 139 7
* 3 136
+ 141 11
= 37 142
imp 143 7
all 144
imp 145 7
imp 146 7
imp 140 147
imp 148 7
imp 149 7
imp 132 150
imp 151 7
imp 152 7
imp 46 153
imp 154 7
imp 155 7
all 156
imp 157 7
imp 158 7
all 159
imp 160 7
* 11 3
+ 37 1
= 162 163
imp 164 7
all 165
imp 166 7
s 49
s 168
= 48 169
imp 170 7
all 171
imp 172 7
imp 173 91
all 174
all 175
s 56
+ 177 3
s 98
s 179
* 180 16
s 181
= 178 182
imp 183 7
all 184
imp 185 7
* 3 182
+ 187 56
= 37 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
imp 195 7
imp 176 196
imp 197 7
imp 198 7
imp 46 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
* 3 16
+ 208 1
= 11 209
imp 210 7
all 211
imp 212 7
imp 207 213
imp 167 214
imp 161 215
imp 125 216
imp 30 217
imp 10 218
all 219
all 220
all 221
all 222
all 223"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget := Derives.app rfl Replay.paProof.2.2 FermatBaseLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (negative fullTarget).denote emptyEnv := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ mem => nomatch mem))
end
end Peanlib.FermatFormal
#print axioms Peanlib.FermatFormal.fullTargetExact
#print axioms Peanlib.FermatFormal.fullDerivation
#print axioms Peanlib.FermatFormal.fullPA
#print axioms Peanlib.FermatFormal.exportedNegative
