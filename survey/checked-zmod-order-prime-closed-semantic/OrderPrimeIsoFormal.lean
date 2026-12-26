import OrderPrimeIsoReplay
import OrderPrimeIsoLinked_unique
import OrderPrimeIsoLinked_pascal
import OrderPrimeIsoLinked_choose
import OrderPrimeIsoLinked_term
import OrderPrimeIsoLinked_prefix
import OrderPrimeIsoLinked_power
import OrderPrimeIsoLinked_lift
import OrderPrimeIsoLinked_terminal
namespace Peanlib.OrderPrimeIsoFormal
open OrderPrimePA.Peanis
noncomputable section
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
def implicationBody : Form → Form :=
  Form.rec (motive := fun _ => Form) .bot (fun _ _ => .bot) (fun _ _ => .bot)
    (fun _ b _ _ => b) (fun _ _ => .bot) (fun _ _ => .bot)
def dropPremises (n : Nat) : Form → Form :=
  Nat.rec (motive := fun _ => Form → Form) (fun p => p)
    (fun _ rec p => rec (implicationBody p)) n
def target_pascal : Form := dropPremises 1 OrderPrimeIsoLinked_pascal.target
theorem derive_pascal : Derives .pa [] target_pascal := (Derives.app rfl OrderPrimeIsoLinked_pascal.paProof.2.2 OrderPrimeIsoLinked_unique.paProof.2.2)
def target_choose : Form := dropPremises 2 OrderPrimeIsoLinked_choose.target
theorem derive_choose : Derives .pa [] target_choose := (Derives.app rfl (Derives.app rfl OrderPrimeIsoLinked_choose.paProof.2.2 derive_pascal) OrderPrimeIsoLinked_unique.paProof.2.2)
def target_term : Form := dropPremises 1 OrderPrimeIsoLinked_term.target
theorem derive_term : Derives .pa [] target_term := (Derives.app rfl OrderPrimeIsoLinked_term.paProof.2.2 derive_choose)
def target_prefix : Form := dropPremises 1 OrderPrimeIsoLinked_prefix.target
theorem derive_prefix : Derives .pa [] target_prefix := (Derives.app rfl OrderPrimeIsoLinked_prefix.paProof.2.2 derive_term)
def target_power : Form := dropPremises 1 OrderPrimeIsoLinked_power.target
theorem derive_power : Derives .pa [] target_power := (Derives.app rfl OrderPrimeIsoLinked_power.paProof.2.2 derive_prefix)
def target_lift : Form := dropPremises 1 OrderPrimeIsoLinked_lift.target
theorem derive_lift : Derives .pa [] target_lift := (Derives.app rfl OrderPrimeIsoLinked_lift.paProof.2.2 derive_power)
def fullTarget : Form := dropPremises 2 OrderPrimeIsoLinked_terminal.target
theorem fullDerivation : Derives .pa [] fullTarget := (Derives.app rfl (Derives.app rfl OrderPrimeIsoLinked_terminal.paProof.2.2 derive_lift) OrderPrimeIsoReplay.paProof.2.2)
def expectedFullTarget : Form := order_prime_pa_table% "z
s 0
s 1
v n0
+ 2 3
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 1 11
s 33
= 4 34
imp 35 7
all 36
imp 37 7
v n2
* 3 34
+ 40 1
= 39 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 38 46
imp 47 7
s 39
+ 49 3
v n7
= 50 51
imp 52 7
all 53
imp 54 7
s 11
+ 56 3
v n3
* 49 58
s 59
= 57 60
imp 61 7
all 62
imp 63 7
* 3 60
+ 65 11
= 5 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 64 71
imp 72 7
v n8
* 11 74
s 75
+ 76 3
s 49
* 78 58
s 79
= 77 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 75
= 5 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
imp 73 93
imp 55 94
all 95
all 96
s 5
+ 98 3
s 13
* 100 11
s 101
= 99 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 5
= 39 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 97 116
imp 117 7
imp 118 7
imp 48 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
s 51
= 50 128
imp 129 7
all 130
imp 131 7
imp 132 94
all 133
all 134
s 58
+ 136 3
s 100
* 138 11
s 139
= 137 140
imp 141 7
all 142
imp 143 7
* 3 140
+ 145 58
= 39 146
imp 147 7
all 148
imp 149 7
imp 150 7
imp 144 151
imp 152 7
imp 153 7
imp 135 154
imp 155 7
imp 156 7
imp 48 157
imp 158 7
imp 159 7
all 160
imp 161 7
imp 162 7
all 163
imp 164 7
+ 1 3
= 166 39
imp 167 7
all 168
imp 169 7
v n6
= 50 171
imp 172 7
all 173
imp 174 7
v n10
s 176
* 11 177
s 178
+ 179 3
= 180 80
imp 181 7
all 182
imp 183 7
+ 85 178
= 5 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
imp 73 192
imp 175 193
all 194
all 195
* 98 11
s 197
= 137 198
imp 199 7
all 200
imp 201 7
* 3 198
+ 203 58
= 39 204
imp 205 7
all 206
imp 207 7
imp 208 7
imp 202 209
imp 210 7
imp 211 7
imp 196 212
imp 213 7
imp 214 7
imp 48 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
* 5 11
+ 39 224
* 5 3
+ 1 226
= 225 227
imp 228 7
all 229
imp 230 7
imp 231 7
all 232
imp 233 7
imp 234 7
imp 223 235
imp 236 7
imp 237 7
all 238
imp 239 7
* 58 3
= 241 11
imp 242 7
all 243
imp 244 7
imp 240 245
imp 245 240
imp 247 7
imp 246 248
imp 249 7
all 250
imp 251 7
imp 170 252
imp 253 7
imp 165 254
imp 127 255
imp 32 256
imp 26 257
all 258
all 259
all 260
all 261"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n3 * n6)) = ((Nat.succ 0) + (n3 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n3 * n6)) = ((Nat.succ 0) + (n3 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))) := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.OrderPrimeIsoFormal
#print axioms Peanlib.OrderPrimeIsoFormal.fullTargetExact
#print axioms Peanlib.OrderPrimeIsoFormal.derive_pascal
#print axioms Peanlib.OrderPrimeIsoFormal.derive_choose
#print axioms Peanlib.OrderPrimeIsoFormal.derive_term
#print axioms Peanlib.OrderPrimeIsoFormal.derive_prefix
#print axioms Peanlib.OrderPrimeIsoFormal.derive_power
#print axioms Peanlib.OrderPrimeIsoFormal.derive_lift
#print axioms Peanlib.OrderPrimeIsoFormal.fullDerivation
#print axioms Peanlib.OrderPrimeIsoFormal.fullPA
#print axioms Peanlib.OrderPrimeIsoFormal.exportedNegative
