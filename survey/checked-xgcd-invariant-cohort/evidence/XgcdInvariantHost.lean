import XgcdTraceHost
namespace Peanlib.XgcdInvariantHost
open Peanlib.XgcdTrace Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Weight (x y r sp sn tp tn:Nat) : Prop := r+x*sn+y*tn=x*sp+y*tp
abbrev InvPA (x y X:Nat) := NEx fun r=>NEx fun sp=>NEx fun sn=>NEx fun tp=>NEx fun tn=>NEx fun b=>NEx fun up=>NEx fun un=>NEx fun vp=>NEx fun vn=>NPair (X=code ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩) (NPair (Weight x y r sp sn tp tn) (Weight x y b up un vp vn))
abbrev InvBuildLaw := ∀ x y r sp sn tp tn b up un vp vn:Nat, Weight x y r sp sn tp tn→Weight x y b up un vp vn→InvPA x y (code ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩)
abbrev InvReadLaw := ∀ x y r sp sn tp tn b up un vp vn:Nat, InvPA x y (code ⟨r,sp,sn,tp,tn,b,up,un,vp,vn⟩)→NPair (Weight x y r sp sn tp tn) (Weight x y b up un vp vn)
abbrev InvTraceLaw := ∀ x y X Y:Nat, TracePA X Y→InvPA x y X→InvPA x y Y
abbrev InvBundle := NPair (TerminalBuildLaw) (NPair (StepBuildLaw) (NPair (TraceBaseLaw) (NPair (TraceExtendLaw) (NPair (InvBuildLaw) (NPair (InvReadLaw) (InvTraceLaw))))))
private theorem leftMul (x p n:Nat) : diff (x*p) (x*n)=Int.ofNat x*diff p n := by
  have E:=Peanis.Analysis.Difference.mul x 0 p n
  rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Peanis.Analysis.Difference.pos] at E
  exact E

theorem weightIff (x y r sp sn tp tn:Nat) : Weight x y r sp sn tp tn ↔ Int.ofNat r=(x:Int)*diff sp sn+(y:Int)*diff tp tn := by
  have R:diff (x*sp+y*tp) (x*sn+y*tn)=Int.ofNat x*diff sp sn+Int.ofNat y*diff tp tn :=
    (Peanis.Analysis.Difference.add _ _ _ _).trans ((congrArg (·+diff (y*tp) (y*tn)) (leftMul x sp sn)).trans (congrArg (Int.ofNat x*diff sp sn+·) (leftMul y tp tn)))
  have Q:=Peanis.Analysis.Difference.eq r 0 (x*sp+y*tp) (x*sn+y*tn)
  constructor
  · intro H
    have E:r+(x*sn+y*tn)=0+(x*sp+y*tp):=(Nat.add_assoc r (x*sn) (y*tn)).symm.trans (H.trans (Nat.zero_add _).symm)
    exact (Peanis.Analysis.Difference.pos r).symm.trans ((Q.mpr E).trans R)
  · intro H
    have E:=Q.mp ((Peanis.Analysis.Difference.pos r).trans (H.trans R.symm))
    exact (Nat.add_assoc r (x*sn) (y*tn)).trans (E.trans (Nat.zero_add _))

theorem invariantFromLaws (T:TerminalBuildLaw) (S:StepBuildLaw) (B:TraceBaseLaw) (E:TraceExtendLaw)
    (IB:InvBuildLaw) (IR:InvReadLaw) (ITr:InvTraceLaw) (x y r b:Nat) (s t u v:Int)
    (P:Int.ofNat r=(x:Int)*s+(y:Int)*t) (Q:Int.ofNat b=(x:Int)*u+(y:Int)*v) :
    Int.ofNat (Nat.xgcdAux r s t b u v).1=(x:Int)*(Nat.xgcdAux r s t b u v).2.1+(y:Int)*(Nat.xgcdAux r s t b u v).2.2 := by
  let a:=initial r s t b u v
  let o:=runState a
  have wr:Weight x y a.r a.sp a.sn a.tp a.tn := by
    apply (weightIff _ _ _ _ _ _ _).mpr
    dsimp [a,initial]
    rw [decodeEncode s,decodeEncode t]
    exact P
  have wb:Weight x y a.b a.up a.un a.vp a.vn := by
    apply (weightIff _ _ _ _ _ _ _).mpr
    dsimp [a,initial]
    rw [decodeEncode u,decodeEncode v]
    exact Q
  have inv:=IB x y a.r a.sp a.sn a.tp a.tn a.b a.up a.un a.vp a.vn wr wb
  have tr:=traceRun T B S E a
  have outInv:=ITr x y (code a) (code o) tr inv
  have outWeights:=IR x y o.r o.sp o.sn o.tp o.tn o.b o.up o.un o.vp o.vn outInv
  have w:Weight x y o.b o.up o.un o.vp o.vn:=Decidable.byContradiction (fun no=>outWeights (fun _ h=>no h))
  have H: Int.ofNat o.b=(x:Int)*diff o.up o.un+(y:Int)*diff o.vp o.vn:=(weightIff _ _ _ _ _ _ _).mp w
  have ag:=initialAgree r s t b u v
  rw [←ag]
  exact H
end Peanlib.XgcdInvariantHost
#print axioms Peanlib.XgcdInvariantHost.weightIff
#print axioms Peanlib.XgcdInvariantHost.invariantFromLaws
