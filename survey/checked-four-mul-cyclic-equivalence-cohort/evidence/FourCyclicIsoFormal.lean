import CompositeCyclicIsoReplay
import CompositeCyclicIsoCompositeLinked_orders
import CompositeCyclicIsoCompositeLinked_three
import CompositeCyclicIsoCompositeLinked_uniq
import CompositeCyclicIsoCompositeLinked_unit
import CompositeCyclicIsoCompositeLinked_strong
import FourCyclicIsoFourCyclicLinked_zero
import FourCyclicIsoFourCyclicLinked_fixed
import FourCyclicIsoFourCyclicLinked_three8
import FourCyclicIsoFourCyclicLinked_generic
import FourCyclicIsoFourCyclicLinked_eight
import FourCyclicIsoFourCyclicLinked_fourneg
import FourCyclicIsoFourCyclicLinked_terminal
namespace Peanlib.FourCyclicIsoFormal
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
def target_generic : Form := dropPremises 2 FourCyclicIsoFourCyclicLinked_generic.target
def target_eight : Form := dropPremises 2 FourCyclicIsoFourCyclicLinked_eight.target
def target_fourneg : Form := dropPremises 2 FourCyclicIsoFourCyclicLinked_fourneg.target
def fullTarget : Form := dropPremises 3 FourCyclicIsoFourCyclicLinked_terminal.target
def expectedFullTarget : Form := composite_cyclic_pa_table% "z
s 0
s 1
s 2
s 3
v n0
* 4 5
= 6 0
v n3
v n2
* 8 9
= 10 0
v n1
* 12 5
= 13 0
* 8 12
* 9 5
+ 15 16
+ 17 0
* 9 12
* 8 5
+ 19 20
+ 21 1
= 18 22
s 12
+ 24 5
= 25 2
bot
imp 26 27
all 28
imp 29 27
= 5 0
v n4
+ 32 0
+ 8 1
= 33 34
imp 35 27
imp 31 36
imp 37 27
imp 38 27
= 5 1
+ 32 1
+ 8 0
= 41 42
imp 43 27
imp 40 44
imp 45 27
imp 39 46
imp 47 27
imp 30 48
imp 49 27
imp 50 27
all 51
imp 52 27
imp 23 53
imp 14 54
imp 11 55
all 56
all 57
all 58
all 59
imp 60 27
imp 7 61
imp 62 27
imp 63 27
imp 7 27
s 9
+ 66 5
* 4 8
= 67 68
imp 69 27
all 70
imp 71 27
= 25 68
imp 73 27
all 74
imp 75 27
* 4 32
* 77 12
+ 10 78
* 77 5
+ 1 80
= 79 81
imp 82 27
all 83
imp 84 27
imp 85 27
all 86
imp 87 27
imp 88 27
imp 76 89
imp 90 27
imp 91 27
imp 72 92
imp 93 27
v n5
* 4 95
= 67 96
imp 97 27
all 98
imp 99 27
= 25 96
imp 101 27
all 102
imp 103 27
v n6
* 4 105
* 106 12
+ 10 107
* 106 5
+ 1 109
= 108 110
imp 111 27
all 112
imp 113 27
imp 114 27
all 115
imp 116 27
imp 117 27
imp 104 118
imp 119 27
imp 120 27
imp 100 121
imp 122 27
+ 2 5
* 1 12
s 125
= 124 126
imp 127 27
all 128
imp 129 27
* 5 126
+ 131 1
= 9 132
imp 133 27
all 134
imp 135 27
imp 136 27
imp 130 137
imp 138 27
= 67 105
imp 140 27
all 141
imp 142 27
* 66 8
s 144
= 25 145
imp 146 27
all 147
imp 148 27
* 5 145
+ 150 12
= 32 151
imp 152 27
all 153
imp 154 27
imp 155 27
imp 149 156
imp 157 27
v n10
* 12 159
s 160
+ 161 5
s 66
* 163 8
s 164
= 162 165
imp 166 27
all 167
imp 168 27
* 5 165
+ 170 160
= 32 171
imp 172 27
all 173
imp 174 27
imp 175 27
imp 169 176
imp 177 27
imp 158 178
imp 143 179
all 180
all 181
s 8
+ 183 5
s 32
* 185 12
s 186
= 184 187
imp 188 27
all 189
imp 190 27
* 5 187
+ 192 8
= 9 193
imp 194 27
all 195
imp 196 27
imp 197 27
imp 191 198
imp 199 27
imp 200 27
imp 182 201
imp 202 27
imp 203 27
imp 139 204
imp 205 27
imp 206 27
all 207
imp 208 27
imp 209 27
all 210
imp 211 27
v n8
* 4 213
* 214 12
+ 9 215
* 214 5
+ 95 217
= 216 218
imp 219 27
all 220
imp 221 27
imp 222 27
all 223
imp 224 27
imp 225 27
imp 212 226
imp 227 27
imp 228 27
v n9
* 12 230
s 231
+ 232 5
= 233 165
imp 234 27
all 235
imp 236 27
+ 170 231
= 32 238
imp 239 27
all 240
imp 241 27
imp 242 27
imp 237 243
imp 244 27
imp 158 245
imp 143 246
all 247
all 248
imp 249 201
imp 250 27
imp 251 27
imp 139 252
imp 253 27
imp 254 27
all 255
imp 256 27
imp 257 27
all 258
imp 259 27
imp 260 226
imp 261 27
imp 229 262
imp 263 27
all 264
imp 265 27
imp 266 27
all 267
imp 268 27
imp 123 269
all 270
all 271
imp 272 27
imp 94 273
imp 274 27
imp 275 27
all 276
imp 277 27
imp 278 27
all 279
imp 280 27
imp 281 27
imp 65 282
imp 283 27
imp 64 284
imp 31 27
imp 286 40
imp 285 287
imp 287 285
imp 289 27
imp 288 290
imp 291 27
all 292"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem derive_unit : Derives .pa [] target_unit := (Derives.app rfl (Derives.app rfl CompositeCyclicIsoCompositeLinked_unit.paProof.2.2 CompositeCyclicIsoReplay.paProof.2.2) CompositeCyclicIsoCompositeLinked_orders.paProof.2.2)
theorem derive_strong : Derives .pa [] target_strong := (Derives.app rfl (Derives.app rfl (Derives.app rfl CompositeCyclicIsoCompositeLinked_strong.paProof.2.2 CompositeCyclicIsoCompositeLinked_three.paProof.2.2) CompositeCyclicIsoCompositeLinked_uniq.paProof.2.2) derive_unit)
theorem derive_generic : Derives .pa [] target_generic := (Derives.app rfl (Derives.app rfl FourCyclicIsoFourCyclicLinked_generic.paProof.2.2 derive_unit) CompositeCyclicIsoCompositeLinked_uniq.paProof.2.2)
theorem derive_eight : Derives .pa [] target_eight := (Derives.app rfl (Derives.app rfl FourCyclicIsoFourCyclicLinked_eight.paProof.2.2 derive_generic) FourCyclicIsoFourCyclicLinked_three8.paProof.2.2)
theorem derive_fourneg : Derives .pa [] target_fourneg := (Derives.app rfl (Derives.app rfl FourCyclicIsoFourCyclicLinked_fourneg.paProof.2.2 derive_strong) derive_eight)
theorem fullDerivation : Derives .pa [] fullTarget := (Derives.app rfl (Derives.app rfl (Derives.app rfl FourCyclicIsoFourCyclicLinked_terminal.paProof.2.2 FourCyclicIsoFourCyclicLinked_zero.paProof.2.2) FourCyclicIsoFourCyclicLinked_fixed.paProof.2.2) derive_fourneg)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) → (((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False)) := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.FourCyclicIsoFormal
#print axioms Peanlib.FourCyclicIsoFormal.fullTargetExact
#print axioms Peanlib.FourCyclicIsoFormal.derive_unit
#print axioms Peanlib.FourCyclicIsoFormal.derive_strong
#print axioms Peanlib.FourCyclicIsoFormal.derive_generic
#print axioms Peanlib.FourCyclicIsoFormal.derive_eight
#print axioms Peanlib.FourCyclicIsoFormal.derive_fourneg
#print axioms Peanlib.FourCyclicIsoFormal.fullDerivation
#print axioms Peanlib.FourCyclicIsoFormal.fullPA
#print axioms Peanlib.FourCyclicIsoFormal.exportedNegative
