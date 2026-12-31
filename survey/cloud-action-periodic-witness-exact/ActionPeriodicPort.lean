import ConjReach
import Mathlib.Dynamics.PeriodicPts.Defs
namespace Peanlib.CloudActionPeriodic
open Peanlib.CloudConjReach Function
universe u v
theorem smulPeriodic {A:Type v} {M:Type u} [Monoid M] [MulAction M A] {m:M} {a:A} {n:Nat} :
    IsPeriodicPt (m•·) n a ↔ m^n•a=a := by
  change (m•·)^[n] a=a↔m^n•a=a
  exact ⟨fun h=>(smulIter m n a).symm.trans h,fun h=>(smulIter m n a).trans h⟩
theorem vaddPeriodic {A:Type v} {M:Type u} [AddMonoid M] [AddAction M A] {m:M} {a:A} {n:Nat} :
    IsPeriodicPt (m+ᵥ·) n a ↔ n•m+ᵥa=a := by
  change (m+ᵥ·)^[n] a=a↔n•m+ᵥa=a
  exact ⟨fun h=>(vaddIter m n a).symm.trans h,fun h=>(vaddIter m n a).trans h⟩
end Peanlib.CloudActionPeriodic
#print axioms Peanlib.CloudActionPeriodic.smulPeriodic
#print axioms Peanlib.CloudActionPeriodic.vaddPeriodic
#check @MulAction.isPeriodicPt_smul_iff
#check @Peanlib.CloudActionPeriodic.smulPeriodic
