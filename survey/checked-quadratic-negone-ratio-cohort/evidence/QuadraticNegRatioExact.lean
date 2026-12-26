import QuadraticNegRatioFormal
import QuadraticNegOneExact
namespace Peanlib.QuadraticNegRatioExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QuadraticUnits Peanlib.QuadraticNegOneExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
private theorem reorder (a b c d:Nat) : (a+b)+(c+d)=(a+c)+(b+d) :=
  (Nat.add_assoc (a+b) c d).symm.trans ((congrArg (·+d) ((Nat.add_assoc a b c).trans ((congrArg (a+·) (Nat.add_comm b c)).trans (Nat.add_assoc a c b).symm))).trans (Nat.add_assoc (a+c) b d))
/-- Coordinate transport only: actual opposite residue squares sum to a multiple of p. -/
theorem sumCong (p:Nat) (pos:0<p) (x y:ZMod p) (h:zpow p 2 x=zneg p (zpow p 2 y)) : CongPA p (x.val*x.val+y.val*y.val) 0 := by
  let a:=x.val*x.val
  let b:=y.val*y.val
  have A:zcast p a=zpow p 2 x := (mulVals p pos x x).trans (powTwo p pos x).symm
  have B:zcast p b=zpow p 2 y := (mulVals p pos y y).trans (powTwo p pos y).symm
  have H:zcast p a=zneg p (zcast p b):=A.trans (h.trans (congrArg (zneg p) B.symm))
  have hc:a%p=(p-b%p)%p := (castVal p a).symm.trans ((congrArg ZMod.val H).trans ((posNegVal (zcast p b) pos).trans (congrArg (fun r=>(p-r)%p) (castVal p b))))
  have sa:=Peanlib.Compare.splitNat pos a
  have sb:=Peanlib.Compare.splitNat pos b
  have sumEq:a+b=p*(a/p+b/p)+(a%p+b%p) := by
    calc
      a+b=(p*(a/p)+a%p)+(p*(b/p)+b%p) := (congrArg (·+b) sa.symm).trans (congrArg ((p*(a/p)+a%p)+·) sb.symm)
      _=(p*(a/p)+p*(b/p))+(a%p+b%p) := reorder _ _ _ _
      _=p*(a/p+b/p)+(a%p+b%p) := by rw [Nat.mul_add]
  letI : Decidable (b%p=0) := Nat.decEq _ _
  by_cases hz:b%p=0
  · have pm:p%p=0:=(Peanlib.Compare.splitUnique (Nat.mod_lt p pos) pos ((Peanlib.Compare.splitNat pos p).trans (show p=p*1+0 by rw [Nat.mul_one,Nat.add_zero]))).2
    have ha:a%p=0:=by rw [hz,Nat.sub_zero,pm] at hc;exact hc
    have e:a+b=p*(a/p+b/p):=by rw [ha,hz,Nat.zero_add,Nat.add_zero] at sumEq;exact sumEq
    intro deny
    apply deny 0
    intro reject
    apply reject (a/p+b/p)
    rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    exact e
  · have ha:a%p=p-b%p:=hc.trans (smallMod pos (Nat.sub_lt pos (Nat.pos_of_ne_zero hz)))
    have residues:a%p+b%p=p:=by rw [ha,Nat.add_comm];exact Peanlib.Compare.addSub (Nat.le_of_lt (Nat.mod_lt b pos))
    have e:a+b=p*((a/p+b/p)+1):=by rw [residues] at sumEq;exact sumEq
    intro deny
    apply deny 0
    intro reject
    apply reject ((a/p+b/p)+1)
    rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    exact e

theorem exact_right (p:Nat) [hp:Fact (factorPrime p)] {x y:ZMod p} (hy:y≠zzero p) (hxy:zpow p 2 x=zneg p (zpow p 2 y)) : p%4≠3 := by
  have large:=factorPrimeLower _ hp.out
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) large
  intro hm
  apply Peanlib.QuadraticLinks.exportedNegative
  intro app rest
  exact Peanlib.QuadraticNegRatioFormal.exportedNegative p (p-1) (p/2) (Nat.pow (p-1) (p/2)) x.val y.val (primePAFromValue _ hp.out) (predeq _ large) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _) (nonzeroPA p pos y hy) (sumCong p pos x y hxy) (residueTo p hm)

theorem exact_left (p:Nat) [hp:Fact (factorPrime p)] {x y:ZMod p} (hx:x≠zzero p) (hxy:zpow p 2 x=zneg p (zpow p 2 y)) : p%4≠3 := by
  have large:=factorPrimeLower _ hp.out
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) large
  have hsum:CongPA p (y.val*y.val+x.val*x.val) 0:=Nat.add_comm (x.val*x.val) (y.val*y.val) ▸ sumCong p pos x y hxy
  intro hm
  apply Peanlib.QuadraticLinks.exportedNegative
  intro app rest
  exact Peanlib.QuadraticNegRatioFormal.exportedNegative p (p-1) (p/2) (Nat.pow (p-1) (p/2)) y.val x.val (primePAFromValue _ hp.out) (predeq _ large) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _) (nonzeroPA p pos x hx) hsum (residueTo p hm)
end Peanlib.QuadraticNegRatioExact
#print axioms Peanlib.QuadraticNegRatioExact.sumCong
#print axioms Peanlib.QuadraticNegRatioExact.exact_right
#print axioms Peanlib.QuadraticNegRatioExact.exact_left
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`ZMod.mod_four_ne_three_of_sq_eq_neg_sq',`Peanlib.QuadraticNegRatioExact.exact_right),(`ZMod.mod_four_ne_three_of_sq_eq_neg_sq,`Peanlib.QuadraticNegRatioExact.exact_left)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax do deps:=deps.push ax
    logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
