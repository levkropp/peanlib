import GroupPowerAdditiveDual
import ModEqSignedDraft
namespace Peanlib.CloudSignedModEqScale
open Peanlib.CloudModEqTransport Peanlib.CloudModEqSigned
open Peanlib.CloudGroupPower Peanlib.CloudGroupPowerAdditiveDual
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {G:Type u} [g:AddCommGroup G]
local instance cleanZero : Zero G := g.toAddGroup.toAddMonoid.toZero
local instance cleanNeg : Neg G := g.toDivisionAddCommMonoid.toSubtractionMonoid.toSubNegMonoid.toNeg

variable {p a b:G} {z:Int}
theorem signedOfScale (h : Rel (z • p) a b) : Rel p a b := by
  obtain ⟨k,e⟩ := signedAddIff.mp h
  refine signedAddIff.mpr ⟨k*z,?_⟩
  rw [zScalarMulRev]
  exact e

theorem signedScale (h : Rel p a b) : Rel (z • p) (z • a) (z • b) := by
  obtain ⟨k,e⟩ := signedAddIff.mp h
  refine signedAddIff.mpr ⟨k,?_⟩
  have he := congrArg (fun x:G=>z • x) e
  rw [zScalarAdd,zScalarComm p k z] at he
  exact he

private theorem signedScalarInj [IsAddTorsionFree G] {z:Int} (hz:z≠0)
    {a b:G} (e:z • a=z • b) : a=b := by
  cases z with
  | ofNat k =>
    have hk : k≠0 := fun h=>hz (congrArg Int.ofNat h)
    change (k:Int) • a=(k:Int) • b at e
    rw [natCastScalar,natCastScalar] at e
    exact (nsmul_right_inj hk).mp e
  | negSucc k =>
    rw [negSuccScalar,negSuccScalar] at e
    have he := congrArg Neg.neg e
    rw [neg_neg,neg_neg] at he
    exact (nsmul_right_inj ((fun (h:k.succ=0)=>nomatch h))).mp he

theorem signedScaleCancel [IsAddTorsionFree G] (hn:z≠0) :
    Rel (z • p) (z • a) (z • b) ↔ Rel p a b := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := signedAddIff.mp h
    refine signedAddIff.mpr ⟨k, signedScalarInj hn ?_⟩
    rw [zScalarAdd,zScalarComm p k z]
    exact e
  · exact signedScale

theorem signedScaleCancelForward [IsAddTorsionFree G] (hn:z≠0) :
    Rel (z • p) (z • a) (z • b) → Rel p a b := (signedScaleCancel hn).mp
end Peanlib.CloudSignedModEqScale
