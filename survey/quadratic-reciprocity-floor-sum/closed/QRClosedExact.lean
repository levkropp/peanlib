import Replay
import QRHostLogic
namespace Peanlib.QR
open KummerVal.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
abbrev ClosedLatticeLaw :=
  ∀ p q:Nat, NPr p → (nDvd p q→False) → nEx fun l=>nEx fun m=>nEx fun x=>nEx fun y=>
    nPair (nQuot p 2 l) (nPair (nQuot q 2 m) (nPair (FloorGraph p q l x) (nPair (FloorGraph q p m y) (x+y=l*m))))
theorem checkedClosedLattice : ClosedLatticeLaw := Replay.exportedNegative
theorem sum_mul_div_add_sum_mul_div_eq_mul (p q : Nat) [hp : Fact (cleanPrime p)] (h : zcast p q ≠ zzero p) :
    floorPrefix p q (p/2) + floorPrefix q p (q/2) = p/2*(q/2) := by
  apply Decidable.byContradiction
  intro bad
  apply checkedClosedLattice p q
    ((nPrimeIff _).mpr ((KummerVal.MathlibView.primeIff _).mpr hp.out))
    (fun hd=>zcastNeDvd hp.out h ((nDvdIff _ _).mp hd))
  intro l hl; apply hl; intro m hm; apply hm; intro x hx; apply hx; intro y hy; apply hy
  intro ql rest; apply rest; intro qm rest; apply rest; intro fx rest; apply rest; intro fy eq
  have eL:l=p/2 := (ndivIff _ _ _).mp ql
  have eM:m=q/2 := (ndivIff _ _ _).mp qm
  have eX:x=floorPrefix p q l := floorValue fx
  have eY:y=floorPrefix q p m := floorValue fy
  apply bad
  calc
    floorPrefix p q (p/2)+floorPrefix q p (q/2)=x+y := by rw [← eL,← eM,← eX,← eY]
    _=l*m := eq
    _=p/2*(q/2) := by rw [eL,eM]
end Peanlib.QR
#print axioms Peanlib.QR.checkedClosedLattice
#print axioms Peanlib.QR.sum_mul_div_add_sum_mul_div_eq_mul
