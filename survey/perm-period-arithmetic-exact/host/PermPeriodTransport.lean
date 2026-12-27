-- DRAFT full source types, original hypotheses preserved.
import PermPeriodCore
open Peanlib.SameCycleCore Peanlib.CycleDomainCore Peanlib.PermPeriodCore
namespace Peanlib.PermPeriodTransport
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {A:Type u}{f g:Equiv.Perm A}{x:A}

theorem exact_pow_apply_eq_self_of_apply_eq_self (hfx:f.toFun x=x):∀ n:Nat,(powCF f n).toFun x=x :=
  periodOneCF f.toFun hfx

theorem exact_zpow_apply_eq_self_of_apply_eq_self (hfx:f.toFun x=x):∀ n:Int,(zpowCF f n).toFun x=x :=
  signedPeriodOneCF f hfx

theorem exact_pow_apply_eq_of_apply_apply_eq_self (hffx:f.toFun (f.toFun x)=x):
    ∀ n:Nat,(powCF f n).toFun x=x∨(powCF f n).toFun x=f.toFun x :=
  periodTwoCF f.toFun hffx

theorem exact_zpow_apply_eq_of_apply_apply_eq_self (hffx:f.toFun (f.toFun x)=x):
    ∀ n:Int,(zpowCF f n).toFun x=x∨(zpowCF f n).toFun x=f.toFun x :=
  signedPeriodTwoCF f hffx

theorem exact_Disjoint_pow_disjoint_pow {σ τ:Equiv.Perm A}(h:∀ x,σ.toFun x=x∨τ.toFun x=x)(m n:Nat):
    ∀ x,(powCF σ m).toFun x=x∨(powCF τ n).toFun x=x :=
  fun x=>(h x).imp (fun h=>periodOneCF σ.toFun h m) (fun h=>periodOneCF τ.toFun h n)

theorem exact_Disjoint_zpow_disjoint_zpow {σ τ:Equiv.Perm A}(h:∀ x,σ.toFun x=x∨τ.toFun x=x)(m n:Int):
    ∀ x,(zpowCF σ m).toFun x=x∨(zpowCF τ n).toFun x=x :=
  fun x=>(h x).imp (fun h=>signedPeriodOneCF σ h m) (fun h=>signedPeriodOneCF τ h n)

theorem exact_set_support_zpow_subset (p:Equiv.Perm A)(n:Int):
    ∀ ⦃x⦄,(zpowCF p n).toFun x≠x→p.toFun x≠x :=
  fun _ hx he=>hx (signedPeriodOneCF p he n)

theorem exact_apply_pow_apply_eq_iff (p:Equiv.Perm A)(n:Nat){x:A}:
    p.toFun ((powCF p n).toFun x)=(powCF p n).toFun x↔p.toFun x=x :=
  ⟨fun h=>equivInjCF (powCF p n) ((commuteStepPA p.toFun n x).symm.trans h),
    fun h=>(commuteStepPA p.toFun n x).trans (congrArg (powCF p n).toFun h)⟩

theorem exact_apply_zpow_apply_eq_iff (p:Equiv.Perm A)(n:Int){x:A}:
    p.toFun ((zpowCF p n).toFun x)=(zpowCF p n).toFun x↔p.toFun x=x :=
  ⟨fun h=>equivInjCF (zpowCF p n) ((signedCommuteStepPA p n x).symm.trans h),
    fun h=>(signedCommuteStepPA p n x).trans (congrArg (zpowCF p n).toFun h)⟩

end Peanlib.PermPeriodTransport
