import IntCastArithmeticPort
import CleanSignedClasses
import Mathlib.Data.Int.ModEq
namespace Peanlib.CloudIntModCast
open Peanlib.CloudIntCastArithmetic Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
variable {G:Type u} [g:AddCommGroupWithOne G] [CharZero G]
local instance cleanIntACM : AddCommMonoid Int := Peanlib.CleanSignedClasses.addComm
local instance cleanIntAM : AddMonoid Int := cleanIntACM.toAddMonoid
local instance cleanGACM : AddCommMonoid G := g.toAddCommGroup.toAddCommMonoid
private theorem castAdd (a b:Int) : ((Int.add a b:Int):G)=(a:G)+(b:G) := iAdd a b
private theorem castSMul (n:Nat) (z:Int) : ((n•z:Int):G)=n•(z:G) := by
  refine propagate (fun k=>((k•z:Int):G)=k•(z:G)) ?_ ?_ n
  · rw [zero_nsmul,zero_nsmul];exact iZero
  · intro k h
    rw [succ_nsmul,succ_nsmul]
    change ((Int.add (k•z) z:Int):G)=k•(z:G)+(z:G)
    rw [castAdd,h]
theorem castModEq {a b z:Int} : AddCommGroup.ModEq (z:G) (a:G) (b:G) ↔ AddCommGroup.ModEq z a b := by
  constructor
  · intro ⟨m,n,h⟩
    refine ⟨m,n,(iInj (α:=G)).mp ?_⟩
    change ((Int.add (m•z) a:Int):G)=((Int.add (n•z) b:Int):G)
    rw [castAdd,castAdd,castSMul,castSMul];exact h
  · intro ⟨m,n,h⟩
    refine ⟨m,n,?_⟩
    have e:=congrArg (Int.cast : Int→G) h
    change ((Int.add (m•z) a:Int):G)=((Int.add (n•z) b:Int):G) at e
    rw [castAdd,castAdd,castSMul,castSMul] at e
    exact e
theorem castModEqNat {a b:Int} {n:Nat} : AddCommGroup.ModEq (n:G) (a:G) (b:G) ↔ AddCommGroup.ModEq (n:Int) a b := by
  have h:=castModEq (G:=G) (a:=a) (b:=b) (z:=Int.ofNat n)
  have e : ((Int.ofNat n:Int):G)=(n:G) := ofNatCF n
  rw [e] at h
  exact h
theorem ofCast {a b z:Int} : AddCommGroup.ModEq (z:G) (a:G) (b:G) → AddCommGroup.ModEq z a b := castModEq.mp
theorem toCast {a b z:Int} : AddCommGroup.ModEq z a b → AddCommGroup.ModEq (z:G) (a:G) (b:G) := castModEq.mpr
end Peanlib.CloudIntModCast
