import TypedLazy
open Lean4Lean NativeTyping RestrictedDependent
namespace TypedUnit

def carrier : VExpr := .const `PUnit [.succ .zero]
def funType : VExpr := .forallE carrier (.forallE carrier carrier)
def lhs : VExpr := .lam carrier (.lam carrier (.bvar 1))
def rhs : VExpr := .lam carrier (.lam carrier (.bvar 0))
def equation : VDefEq := ⟨0,lhs,rhs,funType⟩

/-- The singleton law is authoritative only if independently checked exact
stock definitional equality and the original PUnit signature are available.
A native structure field count is never alone an authority. -/
structure Authority (e:VEnv) where
  equationOK : e.defeqs equation
  signature : e.constants `PUnit = some ⟨1,.sort (.param 0)⟩
  ordered : e.Ordered

theorem carrierTy (e:VEnv) (a:Authority e) (u:Nat) (g:List VExpr) :
    e.HasType u g carrier (.sort (.succ .zero)) := by
  exact .constDF a.signature (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)

theorem typedSingleton (e:VEnv) (a:Authority e) (rank:Nat) (g:List VExpr)
    (x y:VExpr) (hx:e.HasType rank g x carrier) (hy:e.HasType rank g y carrier) :
    e.IsDefEq rank g x y carrier := by
  have eq : e.IsDefEq rank g lhs rhs funType := by
    have h:=VEnv.IsDefEq.extra (uvars:=rank) (Γ:=g) (ls:=[]) a.equationOK (by simp) rfl
    simpa [equation,lhs,rhs,funType,carrier,VExpr.instL,VLevel.inst] using h
  have hx1 : e.HasType rank (carrier::carrier::g) (.bvar 1) carrier := .bvar (.succ .zero)
  have hy1 : e.HasType rank (carrier::carrier::g) (.bvar 0) carrier := .bvar .zero
  have hleft : e.HasType rank (carrier::g) (.lam carrier (.bvar 1)) (.forallE carrier carrier) :=
    .lamDF (carrierTy e a rank _) hx1
  have hright : e.HasType rank (carrier::g) (.lam carrier (.bvar 0)) (.forallE carrier carrier) :=
    .lamDF (carrierTy e a rank _) hy1
  have hl : e.IsDefEq rank g (.app lhs x) (.lam carrier x.lift) (.forallE carrier carrier) := by
    simpa [lhs,carrier,VExpr.inst,VExpr.instVar,VExpr.lift] using VEnv.IsDefEq.beta hleft hx
  have hr : e.IsDefEq rank g (.app rhs x) (.lam carrier (.bvar 0)) (.forallE carrier carrier) := by
    simpa [rhs,carrier,VExpr.inst,VExpr.instVar] using VEnv.IsDefEq.beta hright hx
  have hxy : e.IsDefEq rank g (.lam carrier x.lift) (.lam carrier (.bvar 0)) (.forallE carrier carrier) :=
    .trans (.symm hl) (.trans (.appDF eq hx) hr)
  have hxl : e.HasType rank (carrier::g) x.lift carrier := by
    simpa [VEnv.HasType,carrier,VExpr.lift,VExpr.liftN] using hx.weak a.ordered (B:=carrier)
  have hxEnd : e.IsDefEq rank g (.app (.lam carrier x.lift) y) x carrier := by
    simpa [carrier,VExpr.inst_lift,VExpr.inst] using VEnv.IsDefEq.beta hxl hy
  have hyEnd : e.IsDefEq rank g (.app (.lam carrier (.bvar 0)) y) y carrier := by
    have var : e.HasType rank (carrier::g) (.bvar 0) carrier := .bvar .zero
    simpa [carrier,VExpr.inst,VExpr.instVar] using VEnv.IsDefEq.beta var hy
  exact .trans (.symm hxEnd) (.trans (.appDF hxy hy) hyEnd)

structure RawUnit where
  left : Nat
  right : Nat
  leftType : Nat
  whType : Nat
  rightType : Nat
  name : Name
  leftSteps : Nat
  rightSteps : Nat

/-- As in source unit_like: left type WHNF must be a zero-field structure;
right type must be definitionally equal to it. Restricted to audited PUnit,
different/unsupported heads reject. Raw result must come from independently
checked type reduction. -/
def checkUnit (o:Obs) (auth:Authority o.env) (da:TypedLazy.Authority o.env)
    (c:Nat) (u:RawUnit) : Option (Checked o) := do
  let g ← readCtx o c
  let l ← o.values c u.left
  let r ← o.values c u.right
  let t ← o.values c u.leftType
  let q ← o.values c u.whType
  let s ← o.values c u.rightType
  if h:q=carrier ∧ u.name=`PUnit then
    let lt ← TypedLazy.typed o.env o.U g.gamma l t
    let rt ← TypedLazy.typed o.env o.U g.gamma r s
    let htt ← TypedLazy.typed o.env o.U g.gamma t (.sort (.succ .zero))
    let hss ← TypedLazy.typed o.env o.U g.gamma s (.sort (.succ .zero))
    let tx ← TypedLazy.reduceN o.env da o.U g.gamma t (.sort (.succ .zero)) htt.down u.leftSteps
    let sx ← TypedLazy.reduceN o.env da o.U g.gamma s (.sort (.succ .zero)) hss.down u.rightSteps
    if ht:tx.next=q ∧ sx.next=q then
      let hl : o.env.HasType o.U g.gamma l carrier := .defeqDF ((ht.1.trans h.1) ▸ tx.eq) lt.down
      let hr : o.env.HasType o.U g.gamma r carrier := .defeqDF ((ht.2.trans h.1) ▸ sx.eq) rt.down
      emit o (.C c u.left u.right t) (.eq g l r t) (.defeqDF (.symm ((ht.1.trans h.1) ▸ tx.eq)) (typedSingleton o.env auth o.U g.gamma l r hl hr))
    else none
  else none

#print axioms carrierTy
#print axioms typedSingleton
#print axioms checkUnit
end TypedUnit