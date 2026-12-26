import CompositeCyclicIsoReplay
import CompositeCyclicIsoCompositeLinked_orders
import CompositeCyclicIsoCompositeLinked_three
import CompositeCyclicIsoCompositeLinked_uniq
import CompositeCyclicIsoCompositeLinked_unit
import CompositeCyclicIsoCompositeLinked_strong
import CompositeCyclicIsoCompositeLinked_terminal
namespace Peanlib.CompositeCyclicIsoCompositeCyclicFormal
open CompositeCyclicPA.Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def dropPremises (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n
def target_unit : Form := dropPremises 2 CompositeCyclicIsoCompositeLinked_unit.target
def target_strong : Form := dropPremises 3 CompositeCyclicIsoCompositeLinked_strong.target
def fullTarget : Form := dropPremises 1 CompositeCyclicIsoCompositeLinked_terminal.target
def expectedFullTarget : Form := composite_cyclic_pa_table% "v n2
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
v n1
= 12 2
imp 13 8
= 12 6
imp 15 8
all 16
imp 17 8
= 4 2
imp 19 8
* 12 4
v n3
= 21 22
imp 23 8
all 24
imp 25 8
= 21 0
imp 27 8
all 28
imp 29 8
imp 30 19
imp 26 31
all 32
s 0
+ 34 4
v n4
* 36 22
= 35 37
imp 38 8
all 39
imp 40 8
s 12
+ 42 4
= 43 37
imp 44 8
all 45
imp 46 8
* 22 0
v n5
* 49 36
* 50 12
+ 48 51
* 50 4
+ 2 53
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
all 59
imp 60 8
imp 61 8
imp 47 62
imp 63 8
imp 64 8
imp 41 65
imp 66 8
= 43 50
imp 68 8
all 69
imp 70 8
* 0 0
v n6
* 73 49
* 74 12
+ 72 75
* 74 4
+ 2 77
= 76 78
imp 79 8
all 80
imp 81 8
imp 82 8
all 83
imp 84 8
imp 85 8
imp 71 86
imp 87 8
imp 88 8
imp 71 89
imp 90 8
+ 3 4
* 2 12
s 93
= 92 94
imp 95 8
all 96
imp 97 8
* 4 94
+ 99 2
= 0 100
imp 101 8
all 102
imp 103 8
imp 104 8
imp 98 105
imp 106 8
= 35 73
imp 108 8
all 109
imp 110 8
* 34 22
s 112
= 43 113
imp 114 8
all 115
imp 116 8
* 4 113
+ 118 12
= 36 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
v n9
* 12 127
s 128
+ 129 4
s 34
* 131 22
s 132
= 130 133
imp 134 8
all 135
imp 136 8
* 4 133
+ 138 128
= 36 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 137 144
imp 145 8
imp 126 146
imp 111 147
all 148
all 149
s 22
+ 151 4
s 36
* 153 12
s 154
= 152 155
imp 156 8
all 157
imp 158 8
* 4 155
+ 160 22
= 0 161
imp 162 8
all 163
imp 164 8
imp 165 8
imp 159 166
imp 167 8
imp 168 8
imp 150 169
imp 170 8
imp 171 8
imp 107 172
imp 173 8
imp 174 8
all 175
imp 176 8
imp 177 8
all 178
imp 179 8
v n8
v n7
* 181 182
* 183 12
+ 0 184
* 183 4
+ 36 186
= 185 187
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
imp 194 8
imp 180 195
* 12 181
s 197
+ 198 4
= 199 133
imp 200 8
all 201
imp 202 8
+ 138 197
= 36 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 203 209
imp 210 8
imp 126 211
imp 111 212
all 213
all 214
imp 215 169
imp 216 8
imp 217 8
imp 107 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 195
imp 227 8
imp 196 228
imp 229 8
all 230
all 231
imp 232 8
imp 91 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 67 238
all 239
all 240
imp 33 241
imp 20 242
imp 18 243
imp 14 244
imp 11 245
all 246
all 247"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem derive_unit : Derives .pa [] target_unit := (Derives.app rfl (Derives.app rfl CompositeCyclicIsoCompositeLinked_unit.paProof.2.2 CompositeCyclicIsoReplay.paProof.2.2) CompositeCyclicIsoCompositeLinked_orders.paProof.2.2)
theorem derive_strong : Derives .pa [] target_strong := (Derives.app rfl (Derives.app rfl (Derives.app rfl CompositeCyclicIsoCompositeLinked_strong.paProof.2.2 CompositeCyclicIsoCompositeLinked_three.paProof.2.2) CompositeCyclicIsoCompositeLinked_uniq.paProof.2.2) derive_unit)
theorem fullDerivation : Derives .pa [] fullTarget := (Derives.app rfl CompositeCyclicIsoCompositeLinked_terminal.paProof.2.2 derive_strong)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))))))))) := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.CompositeCyclicIsoCompositeCyclicFormal
#print axioms Peanlib.CompositeCyclicIsoCompositeCyclicFormal.fullTargetExact
#print axioms Peanlib.CompositeCyclicIsoCompositeCyclicFormal.derive_unit
#print axioms Peanlib.CompositeCyclicIsoCompositeCyclicFormal.derive_strong
#print axioms Peanlib.CompositeCyclicIsoCompositeCyclicFormal.fullDerivation
#print axioms Peanlib.CompositeCyclicIsoCompositeCyclicFormal.fullPA
#print axioms Peanlib.CompositeCyclicIsoCompositeCyclicFormal.exportedNegative
