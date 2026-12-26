import PrimitiveRootFormal
import PrimePowerLinked_unique
import PrimePowerLinked_pascal
import PrimePowerLinked_choose
import PrimePowerLinked_term
import PrimePowerLinked_prefix
import PrimePowerLinked_power
import PrimePowerLinked_lift
import PrimePowerLinked_order
import PrimePowerLinked_rankmono
import PrimePowerLinked_rankbound
import PrimePowerLinked_rankinj
import PrimePowerLinked_rankorder
import PrimePowerLinked_rankfinite
import PrimePowerLinked_rank
import PrimePowerLinked_totientprime
import PrimePowerLinked_countdvd
import PrimePowerLinked_countmultiple
import PrimePowerLinked_totientval
import PrimePowerLinked_ordnosmall
import PrimePowerLinked_cpower
import PrimePowerLinked_totient
import PrimePowerLinked_terminal
namespace Peanlib.PrimePowerCyclicFormal
open Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
open Peanlib.PrimitiveRootFormal (dropPremises)
def target_pascal : Form := dropPremises 1 PrimePowerLinked_pascal.target
def target_choose : Form := dropPremises 2 PrimePowerLinked_choose.target
def target_term : Form := dropPremises 1 PrimePowerLinked_term.target
def target_prefix : Form := dropPremises 1 PrimePowerLinked_prefix.target
def target_power : Form := dropPremises 1 PrimePowerLinked_power.target
def target_lift : Form := dropPremises 1 PrimePowerLinked_lift.target
def target_order : Form := dropPremises 2 PrimePowerLinked_order.target
def target_rankbound : Form := dropPremises 1 PrimePowerLinked_rankbound.target
def target_rankinj : Form := dropPremises 1 PrimePowerLinked_rankinj.target
def target_rank : Form := dropPremises 4 PrimePowerLinked_rank.target
def target_totientval : Form := dropPremises 3 PrimePowerLinked_totientval.target
def target_totient : Form := dropPremises 7 PrimePowerLinked_totient.target
def fullTarget : Form := dropPremises 4 PrimePowerLinked_terminal.target
def expectedFullTarget : Form := peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
* 12 3
v n4
s 14
= 13 15
imp 16 8
all 17
imp 18 8
= 3 1
imp 20 8
= 3 6
imp 21 22
imp 19 23
all 24
imp 25 8
imp 11 26
imp 27 8
s 2
+ 29 3
= 30 6
imp 31 8
all 32
imp 33 8
* 1 12
s 35
= 4 36
imp 37 8
all 38
imp 39 8
v n2
* 3 36
+ 42 1
= 41 43
imp 44 8
all 45
imp 46 8
imp 47 8
imp 40 48
imp 49 8
s 41
+ 51 3
v n6
= 52 53
imp 54 8
all 55
imp 56 8
s 12
+ 58 3
* 51 5
s 60
= 59 61
imp 62 8
all 63
imp 64 8
* 3 61
+ 66 12
= 14 67
imp 68 8
all 69
imp 70 8
imp 71 8
imp 65 72
imp 73 8
v n7
s 75
* 12 76
s 77
+ 78 3
s 51
* 80 5
s 81
= 79 82
imp 83 8
all 84
imp 85 8
* 3 82
+ 87 77
= 14 88
imp 89 8
all 90
imp 91 8
imp 92 8
imp 86 93
imp 94 8
imp 74 95
imp 57 96
all 97
all 98
+ 6 3
* 15 12
s 101
= 100 102
imp 103 8
all 104
imp 105 8
* 3 102
+ 107 5
= 41 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 106 113
imp 114 8
imp 115 8
imp 99 116
imp 117 8
imp 118 8
imp 50 119
imp 120 8
imp 121 8
all 122
imp 123 8
imp 124 8
all 125
imp 126 8
= 52 5
imp 128 8
all 129
imp 130 8
= 59 5
imp 132 8
all 133
imp 134 8
* 5 41
* 14 12
+ 136 137
* 14 3
+ 1 139
= 138 140
imp 141 8
all 142
imp 143 8
imp 144 8
all 145
imp 146 8
imp 147 8
imp 135 148
imp 149 8
imp 150 8
imp 131 151
imp 152 8
v n5
= 52 154
imp 155 8
all 156
imp 157 8
= 59 154
imp 159 8
all 160
imp 161 8
* 53 12
+ 136 163
* 53 3
+ 1 165
= 164 166
imp 167 8
all 168
imp 169 8
imp 170 8
all 171
imp 172 8
imp 173 8
imp 162 174
imp 175 8
imp 176 8
imp 158 177
imp 178 8
= 52 75
imp 180 8
all 181
imp 182 8
v n10
* 12 184
s 185
+ 186 3
= 187 82
imp 188 8
all 189
imp 190 8
+ 87 185
= 14 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 191 197
imp 198 8
imp 74 199
imp 57 200
all 201
all 202
imp 203 116
imp 204 8
imp 205 8
imp 50 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
v n8
* 215 12
+ 41 216
* 215 3
+ 154 218
= 217 219
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 8
imp 214 227
imp 228 8
imp 229 8
imp 183 230
imp 231 8
imp 232 8
all 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 179 238
all 239
all 240
imp 241 8
imp 153 242
imp 243 8
imp 244 8
all 245
imp 246 8
imp 247 8
all 248
imp 249 8
imp 127 250
imp 34 251
imp 28 252
all 253
all 254
all 255"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem derive_pascal : Derives .pa [] target_pascal := (Derives.app rfl PrimePowerLinked_pascal.paProof.2.2 PrimePowerLinked_unique.paProof.2.2)
theorem derive_choose : Derives .pa [] target_choose := (Derives.app rfl (Derives.app rfl PrimePowerLinked_choose.paProof.2.2 derive_pascal) PrimePowerLinked_unique.paProof.2.2)
theorem derive_term : Derives .pa [] target_term := (Derives.app rfl PrimePowerLinked_term.paProof.2.2 derive_choose)
theorem derive_prefix : Derives .pa [] target_prefix := (Derives.app rfl PrimePowerLinked_prefix.paProof.2.2 derive_term)
theorem derive_power : Derives .pa [] target_power := (Derives.app rfl PrimePowerLinked_power.paProof.2.2 derive_prefix)
theorem derive_lift : Derives .pa [] target_lift := (Derives.app rfl PrimePowerLinked_lift.paProof.2.2 derive_power)
theorem derive_order : Derives .pa [] target_order := (Derives.app rfl (Derives.app rfl PrimePowerLinked_order.paProof.2.2 derive_lift) PrimitiveOrdersLinked.paProof.2.2)
theorem derive_rankbound : Derives .pa [] target_rankbound := (Derives.app rfl PrimePowerLinked_rankbound.paProof.2.2 PrimePowerLinked_rankmono.paProof.2.2)
theorem derive_rankinj : Derives .pa [] target_rankinj := (Derives.app rfl PrimePowerLinked_rankinj.paProof.2.2 PrimePowerLinked_rankmono.paProof.2.2)
theorem derive_rank : Derives .pa [] target_rank := (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl PrimePowerLinked_rank.paProof.2.2 derive_rankbound) derive_rankinj) PrimePowerLinked_rankorder.paProof.2.2) PrimePowerLinked_rankfinite.paProof.2.2)
theorem derive_totientval : Derives .pa [] target_totientval := (Derives.app rfl (Derives.app rfl (Derives.app rfl PrimePowerLinked_totientval.paProof.2.2 PrimePowerLinked_totientprime.paProof.2.2) PrimePowerLinked_countdvd.paProof.2.2) PrimePowerLinked_countmultiple.paProof.2.2)
theorem derive_totient : Derives .pa [] target_totient := (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl PrimePowerLinked_totient.paProof.2.2 Peanlib.PrimitiveRootFormal.fullDerivation) PrimitiveEulerLinked.paProof.2.2) derive_order) PrimitiveOrdersLinked.paProof.2.2) derive_totientval) PrimePowerLinked_ordnosmall.paProof.2.2) PrimePowerLinked_cpower.paProof.2.2)
theorem fullDerivation : Derives .pa [] fullTarget := (Derives.app rfl (Derives.app rfl (Derives.app rfl (Derives.app rfl PrimePowerLinked_terminal.paProof.2.2 derive_totient) derive_rank) derive_totientval) PrimePowerLinked_cpower.paProof.2.2)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n5 * n6) + (n2 * n7)) = ((Nat.succ 0) + (n2 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n2 * n9)) = (n5 + (n2 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))) := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.PrimePowerCyclicFormal
#print axioms Peanlib.PrimePowerCyclicFormal.fullTargetExact
#print axioms Peanlib.PrimePowerCyclicFormal.derive_pascal
#print axioms Peanlib.PrimePowerCyclicFormal.derive_choose
#print axioms Peanlib.PrimePowerCyclicFormal.derive_term
#print axioms Peanlib.PrimePowerCyclicFormal.derive_prefix
#print axioms Peanlib.PrimePowerCyclicFormal.derive_power
#print axioms Peanlib.PrimePowerCyclicFormal.derive_lift
#print axioms Peanlib.PrimePowerCyclicFormal.derive_order
#print axioms Peanlib.PrimePowerCyclicFormal.derive_rankbound
#print axioms Peanlib.PrimePowerCyclicFormal.derive_rankinj
#print axioms Peanlib.PrimePowerCyclicFormal.derive_rank
#print axioms Peanlib.PrimePowerCyclicFormal.derive_totientval
#print axioms Peanlib.PrimePowerCyclicFormal.derive_totient
#print axioms Peanlib.PrimePowerCyclicFormal.fullDerivation
#print axioms Peanlib.PrimePowerCyclicFormal.fullPA
#print axioms Peanlib.PrimePowerCyclicFormal.exportedNegative
