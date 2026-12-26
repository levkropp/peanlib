import SumTwoSquaresSquarefreeFormal
import SumTwoSquaresDecompRebasedFormal
import SumTwoSquaresSFDecompLinked
import SumTwoSquaresValuationLinked
namespace Peanlib.SumTwoSquaresValuationFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def fullTarget : Form := Peanlib.QuadraticLinks.dropPremises 3 SumTwoSquaresValuationLinked.target
def expectedFullTarget : Form := peanis_table% "v n2
v n1
* 1 1
v n0
* 3 3
+ 2 4
= 0 5
bot
imp 6 7
all 8
imp 9 7
imp 10 7
all 11
imp 12 7
z
s 14
s 15
+ 16 3
= 17 0
imp 18 7
all 19
imp 20 7
* 1 3
v n3
= 22 23
imp 24 7
all 25
imp 26 7
= 3 15
imp 28 7
= 3 0
imp 29 30
imp 27 31
all 32
imp 33 7
imp 21 34
imp 35 7
* 0 3
= 37 23
imp 38 7
all 39
imp 40 7
= 0 14
imp 42 7
s 16
s 44
* 45 1
+ 23 46
* 45 3
+ 44 48
= 47 49
imp 50 7
all 51
imp 52 7
imp 53 7
all 54
imp 55 7
+ 23 3
= 57 15
imp 58 7
all 59
imp 60 7
= 1 14
imp 61 62
= 23 14
imp 64 62
* 15 1
s 66
= 17 67
imp 68 7
all 69
imp 70 7
* 3 67
+ 72 15
= 0 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 71 78
imp 79 7
s 0
+ 81 3
v n7
= 82 83
imp 84 7
all 85
imp 86 7
s 1
+ 88 3
* 81 23
s 90
= 89 91
imp 92 7
all 93
imp 94 7
v n4
* 3 91
+ 97 1
= 96 98
imp 99 7
all 100
imp 101 7
imp 102 7
imp 95 103
imp 104 7
v n8
* 1 106
s 107
+ 108 3
s 81
* 110 23
s 111
= 109 112
imp 113 7
all 114
imp 115 7
* 3 112
+ 117 107
= 96 118
imp 119 7
all 120
imp 121 7
imp 122 7
imp 116 123
imp 124 7
imp 105 125
imp 87 126
all 127
all 128
s 23
+ 130 3
v n5
s 132
* 133 1
s 134
= 131 135
imp 136 7
all 137
imp 138 7
* 3 135
+ 140 23
= 0 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 139 146
imp 147 7
imp 148 7
imp 129 149
imp 150 7
imp 151 7
imp 80 152
imp 153 7
imp 154 7
all 155
imp 156 7
imp 157 7
all 158
imp 159 7
* 3 1
= 161 96
imp 162 7
imp 160 163
imp 164 7
imp 165 7
all 166
imp 167 7
= 17 23
imp 169 7
all 170
imp 171 7
imp 64 7
* 23 3
= 174 1
imp 175 7
all 176
imp 177 7
imp 178 7
imp 173 179
imp 172 180
imp 181 7
imp 168 182
imp 183 7
imp 184 7
imp 65 185
imp 186 7
imp 187 7
imp 63 188
imp 189 7
imp 190 7
all 191
imp 192 7
+ 3 3
= 1 194
imp 195 7
all 196
imp 197 7
imp 193 198
imp 56 199
imp 43 200
imp 41 201
imp 36 202
all 203
all 204
imp 13 205
imp 205 13
imp 207 7
imp 206 208
imp 209 7
all 210
v n6
= 82 212
imp 213 7
all 214
imp 215 7
* 1 83
s 217
+ 218 3
= 219 112
imp 220 7
all 221
imp 222 7
+ 117 217
= 96 224
imp 225 7
all 226
imp 227 7
imp 228 7
imp 223 229
imp 230 7
imp 105 231
imp 216 232
all 233
all 234
s 96
* 236 1
s 237
= 131 238
imp 239 7
all 240
imp 241 7
* 3 238
+ 243 23
= 0 244
imp 245 7
all 246
imp 247 7
imp 248 7
imp 242 249
imp 250 7
imp 251 7
imp 235 252
imp 253 7
imp 254 7
imp 80 255
imp 256 7
imp 257 7
all 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 263 7
all 264
imp 265 7
all 266
all 267
imp 268 7
imp 211 269
imp 270 7"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl (Derives.app rfl (Derives.app rfl SumTwoSquaresValuationLinked.paProof.2.2 Peanlib.SumTwoSquaresSquarefreeFormal.fullDerivation) Peanlib.SumTwoSquaresDecompRebasedFormal.fullDerivation) SumTwoSquaresSFDecompLinked.paProof.2.2
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (((∀ n0 : Nat, (((((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)))))))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.SumTwoSquaresValuationFormal
#print axioms Peanlib.SumTwoSquaresValuationFormal.fullTargetExact
#print axioms Peanlib.SumTwoSquaresValuationFormal.fullDerivation
#print axioms Peanlib.SumTwoSquaresValuationFormal.fullPA
#print axioms Peanlib.SumTwoSquaresValuationFormal.exportedNegative
