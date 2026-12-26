import PellPowerSupport
namespace Peanlib.CheckedPellMultipleMod
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPower Peanlib.Compare
abbrev nMod (m a b:Nat) := nEx fun u=>nEx fun v=>a+m*u=b+m*v
abbrev nSub (a b c:Nat) := nPair (nle b a→b+c=a) (nle a b→c=0)
structure MultipleCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 powerTotal : ∀ a n, nEx (nPower a n)
 mod : ∀ a d m x y, nPell a d m x y → ∀ k u v p j q, nPell a d (m*k) u v → nPower x k p → nSub k 1 j → nPower x j q →
   nPair (nMod (y*y) u p) (nMod (y*y*y) v (k*q*y))
 squareDvd : ∀ a d m x y z w, nPell a d m x y → nPell a d (m*y) z w → nDvd (y*y) w

theorem pow2CF (a:Nat) : Nat.pow a 2=a*a := by change (1*a)*a=a*a;rw [Nat.one_mul]
theorem pow3CF (a:Nat) : Nat.pow a 3=a*a*a := by change (1*a)*a*a=a*a*a;rw [Nat.one_mul]
theorem actualTrace (C:MultipleCert) (a:Nat) (a1:1<a) (n:Nat) : nPell a (a*a-1) n (xnClean a a1 n) (ynClean a a1 n) :=
 (pellIff C.total a (a*a-1) n _ _).mpr rfl

theorem modCF (C:MultipleCert) (a:Nat) (a1:1<a) (n k:Nat) :
 sameMod (Nat.pow (ynClean a a1 n) 2) (xnClean a a1 (n*k)) (Nat.pow (xnClean a a1 n) k) ∧
 sameMod (Nat.pow (ynClean a a1 n) 3) (ynClean a a1 (n*k)) (k*Nat.pow (xnClean a a1 n) (k-1)*ynClean a a1 n) := by
 let x:=xnClean a a1 n
 let y:=ynClean a a1 n
 let u:=xnClean a a1 (n*k)
 let v:=ynClean a a1 (n*k)
 let p:=Nat.pow x k
 let j:=k-1
 let q:=Nat.pow x j
 have H := C.mod a (a*a-1) n x y (actualTrace C a a1 n) k u v p j q (actualTrace C a a1 (n*k))
  ((powerIff C.powerTotal x k p).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((powerIff C.powerTotal x j q).mpr rfl)
 rw [pow2CF,pow3CF]
 exact ⟨(nModEqIff _ _ _).mp (fun no=>H (fun p _=>p no)),(nModEqIff _ _ _).mp (fun no=>H (fun _ q=>q no))⟩

theorem squareDvdCF (C:MultipleCert) (a:Nat) (a1:1<a) (n:Nat) : ynClean a a1 n*ynClean a a1 n ∣ ynClean a a1 (n*ynClean a a1 n) :=
 (nDvdIff _ _).mp (C.squareDvd a (a*a-1) n _ _ _ _ (actualTrace C a a1 n) (actualTrace C a a1 (n*ynClean a a1 n)))
end Peanlib.CheckedPellMultipleMod
#print axioms Peanlib.CheckedPellMultipleMod.modCF
#print axioms Peanlib.CheckedPellMultipleMod.squareDvdCF
