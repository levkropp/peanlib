import GaussianNormMulReplay
import GaussianPrimeFactorIsoGaussianPrimeFactorLinked
namespace Peanlib.GaussianPrimeFactorIsoGaussianPrimeFactorFormal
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
def fullTarget : Form := dropPremises 1 GaussianPrimeFactorIsoGaussianPrimeFactorLinked.target
def expectedFullTarget : Form := gaussian_norm_mul_pa_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
* 3 3
= 26 1
imp 27 7
v n7
v n6
* 29 30
= 31 0
v n5
v n4
* 33 34
= 35 0
v n3
* 37 12
= 38 0
= 11 0
* 29 37
* 30 12
+ 41 42
* 34 5
* 33 3
+ 44 45
+ 43 46
+ 47 0
* 30 37
* 29 12
+ 49 50
* 33 5
* 34 3
+ 52 53
+ 51 54
v n8
+ 55 56
= 48 57
* 29 5
* 30 3
+ 59 60
* 33 37
* 34 12
+ 62 63
+ 61 64
+ 65 0
* 30 5
* 29 3
+ 67 68
* 34 37
* 33 12
+ 70 71
+ 69 72
+ 73 0
= 66 74
+ 29 30
* 76 76
+ 33 34
* 78 78
+ 77 79
= 80 1
imp 81 7
+ 37 12
* 83 83
+ 5 3
* 85 85
+ 84 86
= 87 1
imp 82 88
imp 75 89
imp 58 90
imp 40 91
imp 39 92
imp 36 93
imp 32 94
all 95
all 96
all 97
all 98
all 99
all 100
all 101
all 102
imp 103 7
imp 28 104
imp 105 7
imp 106 7
* 5 5
+ 108 26
= 109 12
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
imp 107 116
imp 25 117
all 118"
theorem fullTargetExact : fullTarget = expectedFullTarget := rfl
theorem fullDerivation : Derives .pa [] fullTarget := (Derives.app rfl GaussianPrimeFactorIsoGaussianPrimeFactorLinked.paProof.2.2 GaussianNormMulReplay.paProof.2.2)
theorem fullPA : fullTarget.scoped 0 0 ∧ fullTarget.firstOrder ∧ Derives .pa [] fullTarget := ⟨rfl,rfl,fullDerivation⟩
theorem exportedNegative : (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((((n0 * n0) = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → ((((((n1 * n5) + (n2 * n6)) + ((n4 * n7) + (n3 * n8))) + 0) = ((((n2 * n5) + (n1 * n6)) + ((n3 * n7) + (n4 * n8))) + n0)) → ((((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) + 0) = ((((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6))) + 0)) → ((((((n1 + n2) * (n1 + n2)) + ((n3 + n4) * (n3 + n4))) = (Nat.succ 0)) → False) → ((((n5 + n6) * (n5 + n6)) + ((n7 + n8) * (n7 + n8))) = (Nat.succ 0))))))))))))))))) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) + (n2 * n2)) = n0) → False)) → False) → False)) → False)))) := (negative_iff fullTarget emptyEnv).mp (sound fullDerivation emptyEnv (fun _ m => nomatch m))
end
end Peanlib.GaussianPrimeFactorIsoGaussianPrimeFactorFormal
#print axioms Peanlib.GaussianPrimeFactorIsoGaussianPrimeFactorFormal.fullTargetExact
#print axioms Peanlib.GaussianPrimeFactorIsoGaussianPrimeFactorFormal.fullDerivation
#print axioms Peanlib.GaussianPrimeFactorIsoGaussianPrimeFactorFormal.fullPA
#print axioms Peanlib.GaussianPrimeFactorIsoGaussianPrimeFactorFormal.exportedNegative
