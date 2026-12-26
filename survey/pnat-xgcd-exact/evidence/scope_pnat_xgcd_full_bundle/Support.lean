import TraceView
namespace Peanlib.PNatXgcdSupport
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PNatXgcdTraceView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
structure Cert where
  inj : TupleInjLaw
  terminal : TerminalBuild
  edge : EdgeBuild
  base : TraceBaseLaw
  extend : TraceExtendLaw
  terminalLaw : TerminalLaw
  nonterminalLaw : NonterminalLaw
  invariant : InvariantLaw
  total : TotalLaw
  functional : FunctionalLaw
  props : GcdPropsLaw
  gcdGraph : GcdGraphLaw
  coeA : CoeALaw
  coeB : CoeBLaw
  special : SpecialLaw

theorem goodU (u:U) : Good (ofU u) := by
  intro no; apply no ((nLtIff _ _).mpr (Nat.succ_pos u.wp)); intro rest
  apply rest ((nLtIff _ _).mpr (Nat.succ_pos u.zp)); intro rest
  exact rest ((nLtIff _ _).mpr (Nat.succ_pos u.ap)) ((nLtIff _ _).mpr (Nat.succ_pos u.bp))

theorem divU (u:U) : DivPA (ofU u).a (ofU u).b u.q u.r := by
  intro no; exact no ((nLtIff _ _).mpr (Nat.mod_lt (u.ap+1) (Nat.succ_pos u.bp))) (Peanlib.Compare.splitNat (Nat.succ_pos u.bp) (u.ap+1))
theorem remPositive (u:U) (hr:u.r≠0) : 0<u.r := Nat.zero_lt_of_ne_zero hr
theorem remPred (u:U) (hr:u.r≠0) : u.r-1+1=u.r := Nat.succ_pred_eq_of_pos (remPositive u hr)
theorem quotPositive (u:U) (hr:u.r=0) : 0<u.q := by
  apply Nat.zero_lt_of_ne_zero
  intro h
  have e : (u.bp+1)*u.q+u.r=u.ap+1 := Peanlib.Compare.splitNat (Nat.succ_pos u.bp) (u.ap+1)
  rw [h,hr,Nat.mul_zero,Nat.add_zero] at e
  cases e
theorem qpSucc (u:U) (hr:u.r=0) : u.qp+1=u.q := Nat.succ_pred_eq_of_pos (quotPositive u hr)
theorem divFinish (u:U) (hr:u.r=0) : DivPA (ofU u).a (ofU u).b (u.qp+1) 0 := by
  rw [qpSucc u hr,←hr]; exact divU u

theorem flipOf (u:U) : ofU u.flip=flipS (ofU u) := rfl
theorem flipInv (s:S) : flipS (flipS s)=s := by cases s; rfl
theorem flipInvU (u:U) : u.flip.flip=u := by cases u; rfl
theorem stepOf (u:U) (hr:u.r≠0) : ofU u.step=stepS (ofU u) u.q u.r := by
  change S.mk (u.y*u.q+u.zp+1) u.y ((u.wp+1)*u.q+u.x) (u.wp+1) (u.bp+1) (u.r-1+1)=S.mk (u.y*u.q+(u.zp+1)) u.y ((u.wp+1)*u.q+u.x) (u.wp+1) (u.bp+1) u.r
  rw [Nat.add_assoc,remPred u hr]
theorem finishOf (u:U) : ofU u.finish=finishS (ofU u) u.qp := by
  change S.mk (u.wp+1) ((u.wp+1)*u.qp+u.x) u.y (u.y*u.qp+u.zp+1) (u.bp+1) (u.bp+1)=S.mk (u.wp+1) ((u.wp+1)*u.qp+u.x) u.y (u.y*u.qp+(u.zp+1)) (u.bp+1) (u.bp+1)
  rw [Nat.add_assoc]
theorem startOf (a b:PNat) : ofU (PNat.XgcdType.start a b)=startS a.val b.val := by
  change S.mk 1 0 0 1 (a.val-1+1) (b.val-1+1)=S.mk 1 0 0 1 a.val b.val
  have ea : a.val-1+1=a.val := Nat.succ_pred_eq_of_pos a.property
  have eb : b.val-1+1=b.val := Nat.succ_pred_eq_of_pos b.property
  rw [ea,eb]
theorem stepLt (u:U) (hr:u.r≠0) : u.step.bp<u.bp := by
  change u.r-1<u.bp
  apply Nat.lt_of_succ_lt_succ
  change u.r-1+1<u.bp+1
  rw [remPred u hr]
  exact Nat.mod_lt (u.ap+1) (Nat.succ_pos u.bp)

theorem reduceUnfold (u:U) : u.reduce = (if _h:u.r=0 then u.finish else u.step.reduce.flip) := by
  delta PNat.XgcdType.reduce
  rw [WellFounded.fix_eq]

theorem reduceEqZero (u:U) (hr:u.r=0) : u.reduce=u.finish := (reduceUnfold u).trans (dif_pos hr)
theorem reduceEqStep (u:U) (hr:u.r≠0) : u.reduce=u.step.reduce.flip := (reduceUnfold u).trans (dif_neg hr)

theorem terminalValue (C:Cert) (u:U) (hr:u.r=0) : TerminalPA (record (ofU u) (ofU u.finish)) := by
  rw [finishOf]
  exact C.terminal (ofU u).w (ofU u).x (ofU u).y (ofU u).z (ofU u).a (ofU u).b u.qp (goodU u) (divFinish u hr)
theorem edgeValue (C:Cert) (u v:U) (hr:u.r≠0) : EdgePA (record (ofU u) (ofU v.flip)) (record (ofU u.step) (ofU v)) := by
  have he := C.edge (ofU u).w (ofU u).x (ofU u).y (ofU u).z (ofU u).a (ofU u).b (flipS (ofU v)).w (flipS (ofU v)).x (flipS (ofU v)).y (flipS (ofU v)).z (flipS (ofU v)).a (flipS (ofU v)).b u.q u.r (goodU u) (divU u) ((nLtIff _ _).mpr (remPositive u hr))
  rw [←flipOf v,←stepOf u hr,flipOf v,flipInv] at he
  exact he

theorem witnessFuel (C:Cert) (fuel:Nat) : ∀ u:U,u.bp<fuel→ReducePA (ofU u) (ofU u.reduce) := by
  induction fuel with
  | zero => intro u h; exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    intro u h
    by_cases hr:u.r=0
    · rw [reduceEqZero u hr]
      intro no; exact no _ (C.base _ (terminalValue C u hr))
    · rw [reduceEqStep u hr]
      intro no
      have hc := ih u.step (Nat.lt_of_lt_of_le (stepLt u hr) (Nat.le_of_lt_succ h))
      apply hc; intro terminal ht
      exact no terminal (C.extend _ _ _ (edgeValue C u u.step.reduce hr) ht)
theorem reduceWitness (C:Cert) (u:U) : ReducePA (ofU u) (ofU u.reduce) := witnessFuel C (u.bp+1) u (Nat.lt_succ_self _)

theorem codeInj (C:Cert) (A B:S) (h:code A=code B) : A=B := by
  cases A with
  | mk w x y z a b =>
    cases B with
    | mk W X Y Z A B =>
      have eqs : w=W ∧ x=X ∧ y=Y ∧ z=Z ∧ a=A ∧ b=B := by
        apply Stable.take; intro deny; apply C.inj w x y z a b W X Y Z A B h
        intro hw rest; apply rest; intro hx rest; apply rest; intro hy rest; apply rest; intro hz rest; apply rest; intro ha hb
        exact deny ⟨hw,hx,hy,hz,ha,hb⟩
      obtain ⟨hw,hx,hy,hz,ha,hb⟩ := eqs
      cases hw; cases hx; cases hy; cases hz; cases ha; cases hb; rfl
theorem ofUInj (u v:U) (h:ofU u=ofU v) : u=v := by
  cases u with
  | mk w x y z a b =>
    cases v with
    | mk W X Y Z A B =>
      have hw : w+1=W+1 := congrArg S.w h
      have hx : x=X := congrArg S.x h
      have hy : y=Y := congrArg S.y h
      have hz : z+1=Z+1 := congrArg S.z h
      have ha : a+1=A+1 := congrArg S.a h
      have hb : b+1=B+1 := congrArg S.b h
      cases Nat.succ.inj hw; cases hx; cases hy; cases Nat.succ.inj hz; cases Nat.succ.inj ha; cases Nat.succ.inj hb; rfl
theorem codeUInj (C:Cert) (u v:U) (h:code (ofU u)=code (ofU v)) : u=v := ofUInj u v (codeInj C _ _ h)
end Peanlib.PNatXgcdSupport
#print axioms Peanlib.PNatXgcdSupport.reduceUnfold
#print axioms Peanlib.PNatXgcdSupport.stepOf
#print axioms Peanlib.PNatXgcdSupport.edgeValue
#print axioms Peanlib.PNatXgcdSupport.reduceWitness
#print axioms Peanlib.PNatXgcdSupport.codeUInj

