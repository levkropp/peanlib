import GaussianNormMulReplay
import GaussianEuclidIsoGaussianEuclidLinked
namespace Peanlib.GaussianEuclidIsoGaussianEuclidFormal
open GaussianNormMulPA.Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def dropPremises (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n
def fullTarget : Form := dropPremises 1 GaussianEuclidIsoGaussianEuclidLinked.target
def expectedFullTarget : Form := gaussian_norm_mul_pa_table% "v n13
v n12
* 0 1
z
= 2 3
v n11
v n10
* 5 6
= 7 3
v n9
v n8
* 9 10
= 11 3
v n7
v n6
* 13 14
= 15 3
v n5
v n4
* 17 18
= 19 3
v n3
v n2
* 21 22
= 23 3
s 3
v n0
+ 25 26
+ 6 9
* 28 28
+ 10 13
* 30 30
+ 29 31
= 27 32
bot
imp 33 34
all 35
imp 36 34
* 0 9
* 1 10
+ 38 39
* 6 14
* 5 13
+ 41 42
+ 40 43
+ 44 18
* 1 9
* 0 10
+ 46 47
* 5 14
* 6 13
+ 49 50
+ 48 51
+ 52 17
= 45 53
* 0 14
* 1 13
+ 55 56
* 5 9
* 6 10
+ 58 59
+ 57 60
+ 61 22
* 1 14
* 0 13
+ 63 64
* 6 9
* 5 10
+ 66 67
+ 65 68
+ 69 21
= 62 70
s 22
+ 72 26
= 73 32
imp 74 34
all 75
imp 76 34
v n1
s 78
+ 79 26
= 80 32
imp 81 34
all 82
imp 83 34
s 25
* 85 22
s 86
+ 87 26
= 88 32
imp 89 34
all 90
imp 91 34
= 17 78
= 18 3
imp 94 34
imp 93 95
imp 96 34
imp 92 97
+ 32 26
= 99 86
imp 100 34
all 101
imp 102 34
= 17 3
+ 78 18
+ 9 10
* 106 106
+ 13 14
* 108 108
+ 107 109
= 105 110
imp 111 34
imp 104 112
imp 113 34
imp 103 114
imp 115 34
imp 98 116
imp 117 34
* 85 78
s 119
+ 120 26
= 121 32
imp 122 34
all 123
imp 124 34
= 21 26
= 22 3
imp 127 34
imp 126 128
imp 129 34
imp 125 130
= 99 119
imp 132 34
all 133
imp 134 34
= 21 3
+ 26 22
= 137 110
imp 138 34
imp 136 139
imp 140 34
imp 135 141
imp 142 34
imp 131 143
imp 144 34
v n14
+ 146 0
* 147 147
+ 1 5
* 149 149
+ 148 150
s 151
+ 152 26
= 153 32
imp 154 34
all 155
imp 156 34
imp 145 157
imp 118 158
imp 84 159
imp 77 160
imp 71 161
imp 54 162
imp 37 163
imp 24 164
imp 20 165
imp 16 166
imp 12 167
imp 8 168
imp 4 169
all 170
all 171
all 172
all 173
all 174
all 175
all 176
all 177
all 178
all 179
all 180
all 181
all 182
all 183"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget := (Derives.app rfl GaussianEuclidIsoGaussianEuclidLinked.paProof.2.2 GaussianNormMulReplay.paProof.2.2)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → ((((((n0 * n4) + (n1 * n5)) + ((n3 * n7) + (n2 * n6))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n7) + (n3 * n6))) + n8)) → ((((((n0 * n7) + (n1 * n6)) + ((n2 * n4) + (n3 * n5))) + n11) = ((((n1 * n7) + (n0 * n6)) + ((n3 * n4) + (n2 * n5))) + n10)) → (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n12)) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → (((n8 = n12) → ((n9 = 0) → False)) → False)) → ((((∀ n14 : Nat, ((((((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))) + n14) = ((Nat.succ (Nat.succ 0)) * n12)) → False)) → False) → (((n8 = 0) → (((n12 + n9) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False)) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n13)) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → (((n10 = n13) → ((n11 = 0) → False)) → False)) → ((((∀ n14 : Nat, ((((((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))) + n14) = ((Nat.succ (Nat.succ 0)) * n13)) → False)) → False) → (((n10 = 0) → (((n13 + n11) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False)) → False)) → False) → ((∀ n14 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3)))) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False)))))))))))))))))))))))))))) := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.GaussianEuclidIsoGaussianEuclidFormal
#print axioms Peanlib.GaussianEuclidIsoGaussianEuclidFormal.fullTargetExact
#print axioms Peanlib.GaussianEuclidIsoGaussianEuclidFormal.fullDerivation
#print axioms Peanlib.GaussianEuclidIsoGaussianEuclidFormal.fullPA
#print axioms Peanlib.GaussianEuclidIsoGaussianEuclidFormal.exportedNegative
