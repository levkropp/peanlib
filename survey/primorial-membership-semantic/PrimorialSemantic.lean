import Exact
namespace Peanlib.PrimorialSemantic
open Peanlib.ScopeListSum Peanlib.PrimorialView Peanlib.PrimorialExact
abbrev Raw : Prop := ∀ n:Nat,(primorial n).primeFactors=n.primesLE
abbrev Coded : Prop := ∀ n p:Nat, factorPrime p → (p∣cleanPrimorial n ↔ p≤n)
theorem codedTarget : Coded := fun n p hp=>@primeDvdIff p n hp
theorem rawToCoded : Raw→Coded := by
  intro h n p hp
  constructor
  · intro hd
    have hm : p∈(primorial n).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,primNonzero n⟩
    exact (Nat.mem_primesLE.mp (Eq.mp (congrArg (fun s=>p∈s) (h n)) hm)).1
  · intro hle
    have hm : p∈n.primesLE := Nat.mem_primesLE.mpr ⟨hle,hp⟩
    exact (Nat.mem_primeFactors.mp (Eq.mpr (congrArg (fun s=>p∈s) (h n)) hm)).2.1
theorem codedToRaw : Coded→Raw := by
  intro h n
  apply Finset.ext
  intro p
  constructor
  · intro hm
    have hs := Nat.mem_primeFactors.mp hm
    exact Nat.mem_primesLE.mpr ⟨(h n p hs.1).mp hs.2.1,hs.1⟩
  · intro hm
    have hs:=Nat.mem_primesLE.mp hm
    exact Nat.mem_primeFactors.mpr ⟨hs.2,(h n p hs.2).mpr hs.1,primNonzero n⟩
theorem closedSemanticEquivalence : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.PrimorialSemantic
#print axioms Peanlib.PrimorialSemantic.rawToCoded
#print axioms Peanlib.PrimorialSemantic.codedToRaw
#print axioms Peanlib.PrimorialSemantic.codedTarget
#print axioms Peanlib.PrimorialSemantic.closedSemanticEquivalence
