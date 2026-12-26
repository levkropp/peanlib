import QuadraticNegOneFormal
import QuadraticNegRatioLinked
namespace Peanlib.QuadraticNegRatioFormal
open Peanis
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
noncomputable def fullTarget : Form := Peanlib.QuadraticLinks.implicationBody QuadraticNegRatioLinked.target
def expectedFullTarget : Form := peanis_table% "z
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
v n1
* 11 3
v n7
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n4
s 27
v n5
= 28 29
= 2 0
v n3
= 32 0
imp 31 33
+ 1 3
= 35 2
imp 36 7
all 37
imp 38 7
s 11
+ 40 3
= 41 2
imp 42 7
all 43
imp 44 7
* 2 27
+ 46 3
= 47 5
imp 48 7
imp 45 49
imp 50 7
imp 51 7
all 52
imp 53 7
imp 39 54
imp 55 7
imp 34 56
imp 57 7
* 1 11
s 59
= 4 60
imp 61 7
all 62
imp 63 7
v n2
* 3 60
+ 66 1
= 65 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 64 72
imp 73 7
s 65
+ 75 3
v n8
= 76 77
imp 78 7
all 79
imp 80 7
* 75 32
s 82
= 41 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 11
= 27 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
v n9
* 11 97
s 98
+ 99 3
s 75
* 101 32
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 98
= 27 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 96 116
imp 81 117
all 118
all 119
s 29
+ 121 3
s 5
* 123 11
s 124
= 122 125
imp 126 7
all 127
imp 128 7
* 3 125
+ 130 29
= 65 131
imp 132 7
all 133
imp 134 7
imp 135 7
imp 129 136
imp 137 7
imp 138 7
imp 120 139
imp 140 7
imp 141 7
imp 74 142
imp 143 7
imp 144 7
all 145
imp 146 7
imp 147 7
all 148
imp 149 7
* 13 11
+ 65 151
* 13 3
+ 0 153
= 152 154
imp 155 7
all 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 161 7
* 32 32
* 65 65
+ 163 164
+ 165 151
= 166 154
imp 167 7
all 168
imp 169 7
imp 170 7
all 171
imp 172 7
s 2
s 174
* 175 11
+ 13 176
* 175 3
+ 174 178
= 177 179
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
imp 186 7
imp 173 187
imp 162 188
imp 150 189
imp 58 190
imp 30 191
imp 26 192
all 193
all 194
all 195
all 196
all 197
all 198"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget :=
  Derives.app rfl QuadraticNegRatioLinked.paProof.2.2 Peanlib.QuadraticNegOneFormal.fullDerivation
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl, rfl, fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((Nat.succ n1) = n0) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = (0 + (n0 * n7))) → False)) → False) → False)) → False) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n4 * n4) + (n5 * n5)) + (n0 * n6)) = (0 + (n0 * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → False)) → False) → False))))))))))))) :=
  (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end Peanlib.QuadraticNegRatioFormal
#print axioms Peanlib.QuadraticNegRatioFormal.fullTargetExact
#print axioms Peanlib.QuadraticNegRatioFormal.fullDerivation
#print axioms Peanlib.QuadraticNegRatioFormal.fullPA
#print axioms Peanlib.QuadraticNegRatioFormal.exportedNegative
