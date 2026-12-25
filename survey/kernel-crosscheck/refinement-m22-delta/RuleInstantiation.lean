import NativeSound
open Lean4Lean SleanNative
namespace SleanRuleInst
variable {env : VEnv} {U : Nat} {G : List VExpr}
/-- Specialize a closed one-binder stock Eq rule using only typed
beta/application equality. Rule authority is the exact closed lambda
equation, not an arbitrary family of instance results. -/
theorem instantiate1 (C : VExpr) (l r a : VExpr)
    (h : env.IsDefEq U G (.lam nty l) (.lam nty r) (.forallE nty C))
    (hl : env.HasType U (nty::G) l C) (hr : env.HasType U (nty::G) r C)
    (ha : env.HasType U G a nty) :
    env.IsDefEq U G (l.inst a) (r.inst a) (C.inst a) :=
  .trans (.symm (.beta hl ha)) (.trans (.appDF h ha) (.beta hr ha))

/-- Two-bindings native Eq theorem specialization. All result types of
the 17 stock arithmetic rules are fixed Nat or Bool constants; domain
Nat is independent of the first argument. The second beta witness is
constructed by audited context substitution, not assuming it. -/
theorem instantiate2 (henv : env.Ordered) (c : Name) (l r a b : VExpr)
    (hN : env.HasType U (nty::G) nty (.sort (.succ .zero)))
    (h : env.IsDefEq U G (.lam nty (.lam nty l)) (.lam nty (.lam nty r))
      (.forallE nty (.forallE nty (.const c []))))
    (hl : env.HasType U (nty::nty::G) l (.const c []))
    (hr : env.HasType U (nty::nty::G) r (.const c []))
    (ha : env.HasType U G a nty) (hb : env.HasType U G b nty) :
    env.IsDefEq U G ((l.inst a 1).inst b) ((r.inst a 1).inst b) (.const c []) := by
  have hL := VEnv.HasType.lam hN hl
  have hR := VEnv.HasType.lam hN hr
  have h1 := instantiate1 (.forallE nty (.const c [])) (.lam nty l) (.lam nty r) a h hL hR ha
  have hl' := VEnv.IsDefEq.instN henv ha (.succ .zero) hl
  have hr' := VEnv.IsDefEq.instN henv ha (.succ .zero) hr
  change env.HasType U (nty::G) (l.inst a 1) (.const c []) at hl'
  change env.HasType U (nty::G) (r.inst a 1) (.const c []) at hr'
  change env.IsDefEq U G (.lam nty (l.inst a 1)) (.lam nty (r.inst a 1))
      (.forallE nty (.const c [])) at h1
  exact instantiate1 (.const c []) (l.inst a 1) (r.inst a 1) b h1 hl' hr' hb

#print axioms instantiate1
#print axioms instantiate2
end SleanRuleInst