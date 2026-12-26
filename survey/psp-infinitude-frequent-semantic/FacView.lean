import PowerView
namespace Peanlib.PspFacView
open Peanlib.Compare Peanlib.ScopeListSum
def facNat : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * facNat n

theorem facPos (n : Nat) : 0 < facNat n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [facNat]
    exact Nat.mul_pos (Nat.succ_pos _) ih

abbrev FacPA (n z:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1) (NPair (∀ i x, NLt i n→Cell a b i x→Cell a b (i+1) ((i+1)*x)) (Cell a b n z))
theorem facWitness (app:AppendLaw) (n:Nat) : FacPA n (facNat n) := by
  intro no; apply tableExists app facNat (n+1)
  intro a ax; apply ax; intro b tf
  apply no a; intro nb; apply nb b
  intro first; apply first (firstCell tf)
  intro rest; apply rest
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    rw [ex]
    exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
end Peanlib.PspFacView
#print axioms Peanlib.PspFacView.facWitness
#print axioms Peanlib.PspFacView.facPos
