import PellRecurrenceSupport
namespace Peanlib.CheckedPellAdd
open Peanlib.CheckedPellRecurrence Peanlib.Compare
structure AddCert : Prop where
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 add : ∀ a d m x y, nPell a d m x y → ∀ n u v z w, nPell a d n u v → nPell a d (m+n) z w →
 nPair (z=x*u+d*y*v) (w=x*v+y*u)

theorem addCF (C:AddCert) (a d m n:Nat) :
 (pairNat a d (m+n)).1=(pairNat a d m).1*(pairNat a d n).1+d*(pairNat a d m).2*(pairNat a d n).2 ∧
 (pairNat a d (m+n)).2=(pairNat a d m).1*(pairNat a d n).2+(pairNat a d m).2*(pairNat a d n).1 := by
 let x := (pairNat a d m).1
 let y := (pairNat a d m).2
 let u := (pairNat a d n).1
 let v := (pairNat a d n).2
 let z := (pairNat a d (m+n)).1
 let w := (pairNat a d (m+n)).2
 have hm : nPell a d m x y := (pellIff C.total a d m x y).mpr rfl
 have hn : nPell a d n u v := (pellIff C.total a d n u v).mpr rfl
 have hmn : nPell a d (m+n) z w := (pellIff C.total a d (m+n) z w).mpr rfl
 have H := C.add a d m x y hm n u v z w hn hmn
 exact ⟨Decidable.byContradiction (fun no=>H (fun p _=>no p)),Decidable.byContradiction (fun no=>H (fun _ q=>no q))⟩
end Peanlib.CheckedPellAdd
#print axioms Peanlib.CheckedPellAdd.addCF
