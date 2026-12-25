import Mathlib.Data.PNat.Defs
namespace Peanlib.PNatAuxSupport
theorem auxGraph (k : PNat) (r q : Nat) :
    (r=0 → (k.modDivAux r q).1.val=k.val ∧ (k.modDivAux r q).2=q.pred) ∧
    (0<r → (k.modDivAux r q).1.val=r ∧ (k.modDivAux r q).2=q) := by
  cases r with
  | zero => exact ⟨fun _ => ⟨rfl,rfl⟩,fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ r => exact ⟨fun h => Nat.noConfusion h,fun _ => ⟨rfl,rfl⟩⟩
theorem predGraph (q : Nat) : (q=0 → q.pred=0) ∧ (0<q → q.pred+1=q) := by
  cases q with
  | zero => exact ⟨fun _ => rfl,fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ q => exact ⟨fun h => Nat.noConfusion h,fun _ => rfl⟩
end Peanlib.PNatAuxSupport
#print axioms Peanlib.PNatAuxSupport.auxGraph
#print axioms Peanlib.PNatAuxSupport.predGraph
