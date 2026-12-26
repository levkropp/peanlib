import PellRecurrenceSupport
namespace Peanlib.CheckedPellModular
open Peanlib.CheckedPellRecurrence Peanlib.Compare
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
structure ModCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 pred : ∀ a d m, a=m+1 → a*a=d+1 → ∀ n x y, nPell a d n x y → nPair (nMod m x 1) (nMod m y n)
 parity : ∀ a d, a*a=d+1 → ∀ n x y, nPell a d n x y → nMod 2 y n
 parameter : ∀ a d b e m, a*a=d+1 → b*b=e+1 → nMod m a b → ∀ n x y z w,
   nPell a d n x y → nPell b e n z w → nPair (nMod m x z) (nMod m y w)

theorem paramCF (a:Nat) (h:1<a) : a*a=(a*a-1)+1 := by
 have h' : 1≤a := Nat.le_of_lt h
 have hp : 1≤a*a := Nat.mul_le_mul h' h'
 exact (Peanlib.Compare.addSub hp).symm.trans (Nat.add_comm 1 (a*a-1))
theorem predCF (a:Nat) (h:1<a) : a=(a-1)+1 :=
 (Peanlib.Compare.addSub (Nat.le_of_lt h)).symm.trans (Nat.add_comm 1 (a-1))
theorem actualTrace (C:ModCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl

theorem modPredCF (C:ModCert) (a:Nat) (a1:1<a) (n:Nat) : sameMod (a-1) (ynClean a a1 n) n := by
 have H := C.pred a (a*a-1) (a-1) (predCF a a1) (paramCF a a1) n _ _ (actualTrace C a a1 n)
 exact (nModEqIff _ _ _).mp (fun no=>H (fun _ p=>p no))
theorem modTwoCF (C:ModCert) (a:Nat) (a1:1<a) (n:Nat) : sameMod 2 (ynClean a a1 n) n :=
 (nModEqIff _ _ _).mp (C.parity a (a*a-1) (paramCF a a1) n _ _ (actualTrace C a a1 n))
theorem modParameterCF (C:ModCert) {a b c:Nat} (a1:1<a) (b1:1<b) (h:sameMod c a b) (n:Nat) :
 sameMod c (xnClean a a1 n) (xnClean b b1 n) ∧ sameMod c (ynClean a a1 n) (ynClean b b1 n) := by
 have H := C.parameter a (a*a-1) b (b*b-1) c (paramCF a a1) (paramCF b b1) ((nModEqIff _ _ _).mpr h) n _ _ _ _ (actualTrace C a a1 n) (actualTrace C b b1 n)
 exact ⟨(nModEqIff _ _ _).mp (fun no=>H (fun p _=>p no)),(nModEqIff _ _ _).mp (fun no=>H (fun _ p=>p no))⟩
end Peanlib.CheckedPellModular
#print axioms Peanlib.CheckedPellModular.modPredCF
#print axioms Peanlib.CheckedPellModular.modTwoCF
#print axioms Peanlib.CheckedPellModular.modParameterCF
