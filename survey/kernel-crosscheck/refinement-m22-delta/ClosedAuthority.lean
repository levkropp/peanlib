import RuleInstantiation
open Lean4Lean SleanNative CompactDependent
namespace SleanAuthority
variable {env : VEnv} {U : Nat} {G : List VExpr}
def x : VExpr := .bvar 0
def y : VExpr := .bvar 1
def fn1 (b : VExpr) := VExpr.lam nty b
def fn2 (b : VExpr) := VExpr.lam nty (VExpr.lam nty b)
def typ1 (C : VExpr) := VExpr.forallE nty C
def typ2 (C : VExpr) := VExpr.forallE nty (VExpr.forallE nty C)
structure Sig (env : VEnv) where
  nat : env.constants ``Nat = some ⟨0,.sort (.succ .zero)⟩
  zero : env.constants ``Nat.zero = some ⟨0,nty⟩
  succ : env.constants ``Nat.succ = some ⟨0,typ1 nty⟩
  pred : env.constants ``Nat.pred = some ⟨0,typ1 nty⟩
  add : env.constants ``Nat.add = some ⟨0,typ2 nty⟩
  mul : env.constants ``Nat.mul = some ⟨0,typ2 nty⟩
  sub : env.constants ``Nat.sub = some ⟨0,typ2 nty⟩
  pow : env.constants ``Nat.pow = some ⟨0,typ2 nty⟩
  beq : env.constants ``Nat.beq = some ⟨0,typ2 bty⟩
  ble : env.constants ``Nat.ble = some ⟨0,typ2 bty⟩
  tt : env.constants ``Bool.true = some ⟨0,bty⟩
  ff : env.constants ``Bool.false = some ⟨0,bty⟩
theorem typedConst (c : Name) (T : VExpr) (h : env.constants c = some ⟨0,T⟩)
    (hc : T.instL [] = T) : env.HasType U G (.const c []) T := by
  rw [← hc]
  exact .constDF h (by simp) (by simp) rfl .nil
theorem variable0 : env.HasType U (nty::G) x nty := .bvar .zero
theorem variable1 : env.HasType U (nty::nty::G) y nty := .bvar (.succ .zero)
theorem Sig.natTy (s : Sig env) : env.HasType U G (.const ``Nat []) (.sort (.succ .zero)) := typedConst _ _ s.nat rfl
theorem Sig.zeroTy (s : Sig env) : env.HasType U G (.const ``Nat.zero []) nty := typedConst _ _ s.zero rfl
theorem Sig.succTy (s : Sig env) : env.HasType U G (.const ``Nat.succ []) (typ1 nty) := typedConst _ _ s.succ rfl
theorem Sig.predTy (s : Sig env) : env.HasType U G (.const ``Nat.pred []) (typ1 nty) := typedConst _ _ s.pred rfl
theorem Sig.addTy (s : Sig env) : env.HasType U G (.const ``Nat.add []) (typ2 nty) := typedConst _ _ s.add rfl
theorem Sig.mulTy (s : Sig env) : env.HasType U G (.const ``Nat.mul []) (typ2 nty) := typedConst _ _ s.mul rfl
theorem Sig.subTy (s : Sig env) : env.HasType U G (.const ``Nat.sub []) (typ2 nty) := typedConst _ _ s.sub rfl
theorem Sig.powTy (s : Sig env) : env.HasType U G (.const ``Nat.pow []) (typ2 nty) := typedConst _ _ s.pow rfl
theorem Sig.beqTy (s : Sig env) : env.HasType U G (.const ``Nat.beq []) (typ2 bty) := typedConst _ _ s.beq rfl
theorem Sig.bleTy (s : Sig env) : env.HasType U G (.const ``Nat.ble []) (typ2 bty) := typedConst _ _ s.ble rfl
theorem Sig.ttTy (s : Sig env) : env.HasType U G (.const ``Bool.true []) bty := typedConst _ _ s.tt rfl
theorem Sig.ffTy (s : Sig env) : env.HasType U G (.const ``Bool.false []) bty := typedConst _ _ s.ff rfl
theorem Sig.numTy (s : Sig env) (n : Nat) : env.HasType U G (natSem n) nty := by
  induction n with
  | zero => exact s.zeroTy
  | succ n ih => exact .appDF s.succTy ih
theorem Sig.succApp (s : Sig env) (ha : env.HasType U G a nty) : env.HasType U G (SleanNative.succ a) nty := .appDF s.succTy ha
theorem Sig.predApp (s : Sig env) (ha : env.HasType U G a nty) : env.HasType U G (SleanNative.pred a) nty := .appDF s.predTy ha
theorem Sig.addApp (s : Sig env) (ha : env.HasType U G a nty) (hb : env.HasType U G b nty) : env.HasType U G (SleanNative.add a b) nty := .appDF (.appDF s.addTy ha) hb
theorem Sig.mulApp (s : Sig env) (ha : env.HasType U G a nty) (hb : env.HasType U G b nty) : env.HasType U G (SleanNative.mul a b) nty := .appDF (.appDF s.mulTy ha) hb
theorem Sig.subApp (s : Sig env) (ha : env.HasType U G a nty) (hb : env.HasType U G b nty) : env.HasType U G (SleanNative.sub a b) nty := .appDF (.appDF s.subTy ha) hb
theorem Sig.powApp (s : Sig env) (ha : env.HasType U G a nty) (hb : env.HasType U G b nty) : env.HasType U G (SleanNative.power a b) nty := .appDF (.appDF s.powTy ha) hb
theorem Sig.beqApp (s : Sig env) (ha : env.HasType U G a nty) (hb : env.HasType U G b nty) : env.HasType U G (SleanNative.beq a b) bty := .appDF (.appDF s.beqTy ha) hb
theorem Sig.bleApp (s : Sig env) (ha : env.HasType U G a nty) (hb : env.HasType U G b nty) : env.HasType U G (SleanNative.ble a b) bty := .appDF (.appDF s.bleTy ha) hb
structure ClosedRules (env : VEnv) (U : Nat) (G : List VExpr) where
  addZ : env.IsDefEq U G (fn1 (SleanNative.add x (natSem 0))) (fn1 x) (typ1 nty)
  addS : env.IsDefEq U G (fn2 (SleanNative.add y (SleanNative.succ x))) (fn2 (SleanNative.succ (SleanNative.add y x))) (typ2 nty)
  mulZ : env.IsDefEq U G (fn1 (SleanNative.mul x (natSem 0))) (fn1 (natSem 0)) (typ1 nty)
  mulS : env.IsDefEq U G (fn2 (SleanNative.mul y (SleanNative.succ x))) (fn2 (SleanNative.add (SleanNative.mul y x) y)) (typ2 nty)
  subZ : env.IsDefEq U G (fn1 (SleanNative.sub x (natSem 0))) (fn1 x) (typ1 nty)
  subS : env.IsDefEq U G (fn2 (SleanNative.sub y (SleanNative.succ x))) (fn2 (SleanNative.pred (SleanNative.sub y x))) (typ2 nty)
  predZ : env.IsDefEq U G (SleanNative.pred (natSem 0)) (natSem 0) nty
  predS : env.IsDefEq U G (fn1 (SleanNative.pred (SleanNative.succ x))) (fn1 x) (typ1 nty)
  powZ : env.IsDefEq U G (fn1 (SleanNative.power x (natSem 0))) (fn1 (natSem 1)) (typ1 nty)
  powS : env.IsDefEq U G (fn2 (SleanNative.power y (SleanNative.succ x))) (fn2 (SleanNative.mul (SleanNative.power y x) y)) (typ2 nty)
  beqZZ : env.IsDefEq U G (SleanNative.beq (natSem 0) (natSem 0)) (boolSem true) bty
  beqZS : env.IsDefEq U G (fn1 (SleanNative.beq (natSem 0) (SleanNative.succ x))) (fn1 (boolSem false)) (typ1 bty)
  beqSZ : env.IsDefEq U G (fn1 (SleanNative.beq (SleanNative.succ x) (natSem 0))) (fn1 (boolSem false)) (typ1 bty)
  beqSS : env.IsDefEq U G (fn2 (SleanNative.beq (SleanNative.succ y) (SleanNative.succ x))) (fn2 (SleanNative.beq y x)) (typ2 bty)
  bleZ : env.IsDefEq U G (fn1 (SleanNative.ble (natSem 0) x)) (fn1 (boolSem true)) (typ1 bty)
  bleSZ : env.IsDefEq U G (fn1 (SleanNative.ble (SleanNative.succ x) (natSem 0))) (fn1 (boolSem false)) (typ1 bty)
  bleSS : env.IsDefEq U G (fn2 (SleanNative.ble (SleanNative.succ y) (SleanNative.succ x))) (fn2 (SleanNative.ble y x)) (typ2 bty)
theorem authority (henv : env.Ordered) (sig : Sig env) (rules : ClosedRules env U G) : Authority env U G where
  zeroTy := sig.zeroTy
  succTy := sig.succTy
  predTy := sig.predTy
  addTy := sig.addTy
  mulTy := sig.mulTy
  addZ := fun a => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 nty (SleanNative.add x (natSem 0)) x (natSem a) rules.addZ (sig.addApp variable0 (sig.numTy 0)) variable0 (sig.numTy a)
  addS := fun a b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate2 henv ``Nat (SleanNative.add y (SleanNative.succ x)) (SleanNative.succ (SleanNative.add y x)) (natSem a) (natSem b) sig.natTy rules.addS (sig.addApp variable1 (sig.succApp variable0)) (sig.succApp (sig.addApp variable1 variable0)) (sig.numTy a) (sig.numTy b)
  mulZ := fun a => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 nty (SleanNative.mul x (natSem 0)) (natSem 0) (natSem a) rules.mulZ (sig.mulApp variable0 (sig.numTy 0)) (sig.numTy 0) (sig.numTy a)
  mulS := fun a b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate2 henv ``Nat (SleanNative.mul y (SleanNative.succ x)) (SleanNative.add (SleanNative.mul y x) y) (natSem a) (natSem b) sig.natTy rules.mulS (sig.mulApp variable1 (sig.succApp variable0)) (sig.addApp (sig.mulApp variable1 variable0) variable1) (sig.numTy a) (sig.numTy b)
  subZ := fun a => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 nty (SleanNative.sub x (natSem 0)) x (natSem a) rules.subZ (sig.subApp variable0 (sig.numTy 0)) variable0 (sig.numTy a)
  subS := fun a b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate2 henv ``Nat (SleanNative.sub y (SleanNative.succ x)) (SleanNative.pred (SleanNative.sub y x)) (natSem a) (natSem b) sig.natTy rules.subS (sig.subApp variable1 (sig.succApp variable0)) (sig.predApp (sig.subApp variable1 variable0)) (sig.numTy a) (sig.numTy b)
  predZ := rules.predZ
  predS := fun a => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 nty (SleanNative.pred (SleanNative.succ x)) x (natSem a) rules.predS (sig.predApp (sig.succApp variable0)) variable0 (sig.numTy a)
  powZ := fun a => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 nty (SleanNative.power x (natSem 0)) (natSem 1) (natSem a) rules.powZ (sig.powApp variable0 (sig.numTy 0)) (sig.numTy 1) (sig.numTy a)
  powS := fun a b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate2 henv ``Nat (SleanNative.power y (SleanNative.succ x)) (SleanNative.mul (SleanNative.power y x) y) (natSem a) (natSem b) sig.natTy rules.powS (sig.powApp variable1 (sig.succApp variable0)) (sig.mulApp (sig.powApp variable1 variable0) variable1) (sig.numTy a) (sig.numTy b)
  beqZZ := rules.beqZZ
  beqZS := fun b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 bty (SleanNative.beq (natSem 0) (SleanNative.succ x)) (boolSem false) (natSem b) rules.beqZS (sig.beqApp (sig.numTy 0) (sig.succApp variable0)) sig.ffTy (sig.numTy b)
  beqSZ := fun a => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 bty (SleanNative.beq (SleanNative.succ x) (natSem 0)) (boolSem false) (natSem a) rules.beqSZ (sig.beqApp (sig.succApp variable0) (sig.numTy 0)) sig.ffTy (sig.numTy a)
  beqSS := fun a b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate2 henv ``Bool (SleanNative.beq (SleanNative.succ y) (SleanNative.succ x)) (SleanNative.beq y x) (natSem a) (natSem b) sig.natTy rules.beqSS (sig.beqApp (sig.succApp variable1) (sig.succApp variable0)) (sig.beqApp variable1 variable0) (sig.numTy a) (sig.numTy b)
  bleZ := fun b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 bty (SleanNative.ble (natSem 0) x) (boolSem true) (natSem b) rules.bleZ (sig.bleApp (sig.numTy 0) variable0) sig.ttTy (sig.numTy b)
  bleSZ := fun a => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate1 bty (SleanNative.ble (SleanNative.succ x) (natSem 0)) (boolSem false) (natSem a) rules.bleSZ (sig.bleApp (sig.succApp variable0) (sig.numTy 0)) sig.ffTy (sig.numTy a)
  bleSS := fun a b => by
    simpa [fn1,fn2,typ1,typ2,nty,bty,x,y,succ,pred,add,mul,sub,power,beq,ble,VExpr.inst,VExpr.instVar,natSem_lift,natSem_inst,natSem,boolSem] using SleanRuleInst.instantiate2 henv ``Bool (SleanNative.ble (SleanNative.succ y) (SleanNative.succ x)) (SleanNative.ble y x) (natSem a) (natSem b) sig.natTy rules.bleSS (sig.bleApp (sig.succApp variable1) (sig.succApp variable0)) (sig.bleApp variable1 variable0) (sig.numTy a) (sig.numTy b)
#print axioms authority
def mkRule (lhs rhs type : VExpr) : VDefEq := ⟨0,lhs,rhs,type⟩
def finiteRules : List (Name × VDefEq) :=
  [
    (`NativeRules.addZ, mkRule (fn1 (SleanNative.add x (natSem 0))) (fn1 x) (typ1 nty)),
    (`NativeRules.addS, mkRule (fn2 (SleanNative.add y (SleanNative.succ x))) (fn2 (SleanNative.succ (SleanNative.add y x))) (typ2 nty)),
    (`NativeRules.mulZ, mkRule (fn1 (SleanNative.mul x (natSem 0))) (fn1 (natSem 0)) (typ1 nty)),
    (`NativeRules.mulS, mkRule (fn2 (SleanNative.mul y (SleanNative.succ x))) (fn2 (SleanNative.add (SleanNative.mul y x) y)) (typ2 nty)),
    (`NativeRules.subZ, mkRule (fn1 (SleanNative.sub x (natSem 0))) (fn1 x) (typ1 nty)),
    (`NativeRules.subS, mkRule (fn2 (SleanNative.sub y (SleanNative.succ x))) (fn2 (SleanNative.pred (SleanNative.sub y x))) (typ2 nty)),
    (`NativeRules.predZ, mkRule (SleanNative.pred (natSem 0)) (natSem 0) nty),
    (`NativeRules.predS, mkRule (fn1 (SleanNative.pred (SleanNative.succ x))) (fn1 x) (typ1 nty)),
    (`NativeRules.powZ, mkRule (fn1 (SleanNative.power x (natSem 0))) (fn1 (natSem 1)) (typ1 nty)),
    (`NativeRules.powS, mkRule (fn2 (SleanNative.power y (SleanNative.succ x))) (fn2 (SleanNative.mul (SleanNative.power y x) y)) (typ2 nty)),
    (`NativeRules.beqZZ, mkRule (SleanNative.beq (natSem 0) (natSem 0)) (boolSem true) bty),
    (`NativeRules.beqZS, mkRule (fn1 (SleanNative.beq (natSem 0) (SleanNative.succ x))) (fn1 (boolSem false)) (typ1 bty)),
    (`NativeRules.beqSZ, mkRule (fn1 (SleanNative.beq (SleanNative.succ x) (natSem 0))) (fn1 (boolSem false)) (typ1 bty)),
    (`NativeRules.beqSS, mkRule (fn2 (SleanNative.beq (SleanNative.succ y) (SleanNative.succ x))) (fn2 (SleanNative.beq y x)) (typ2 bty)),
    (`NativeRules.bleZ, mkRule (fn1 (SleanNative.ble (natSem 0) x)) (fn1 (boolSem true)) (typ1 bty)),
    (`NativeRules.bleSZ, mkRule (fn1 (SleanNative.ble (SleanNative.succ x) (natSem 0))) (fn1 (boolSem false)) (typ1 bty)),
    (`NativeRules.bleSS, mkRule (fn2 (SleanNative.ble (SleanNative.succ y) (SleanNative.succ x))) (fn2 (SleanNative.ble y x)) (typ2 bty))
  ]

theorem fromFinite (h : ∀ r ∈ finiteRules, env.defeqs r.2) : ClosedRules env U G where
  addZ := by
    have hr := h (`NativeRules.addZ, mkRule (fn1 (SleanNative.add x (natSem 0))) (fn1 x) (typ1 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  addS := by
    have hr := h (`NativeRules.addS, mkRule (fn2 (SleanNative.add y (SleanNative.succ x))) (fn2 (SleanNative.succ (SleanNative.add y x))) (typ2 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  mulZ := by
    have hr := h (`NativeRules.mulZ, mkRule (fn1 (SleanNative.mul x (natSem 0))) (fn1 (natSem 0)) (typ1 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  mulS := by
    have hr := h (`NativeRules.mulS, mkRule (fn2 (SleanNative.mul y (SleanNative.succ x))) (fn2 (SleanNative.add (SleanNative.mul y x) y)) (typ2 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  subZ := by
    have hr := h (`NativeRules.subZ, mkRule (fn1 (SleanNative.sub x (natSem 0))) (fn1 x) (typ1 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  subS := by
    have hr := h (`NativeRules.subS, mkRule (fn2 (SleanNative.sub y (SleanNative.succ x))) (fn2 (SleanNative.pred (SleanNative.sub y x))) (typ2 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  predZ := by
    have hr := h (`NativeRules.predZ, mkRule (SleanNative.pred (natSem 0)) (natSem 0) nty) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  predS := by
    have hr := h (`NativeRules.predS, mkRule (fn1 (SleanNative.pred (SleanNative.succ x))) (fn1 x) (typ1 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  powZ := by
    have hr := h (`NativeRules.powZ, mkRule (fn1 (SleanNative.power x (natSem 0))) (fn1 (natSem 1)) (typ1 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  powS := by
    have hr := h (`NativeRules.powS, mkRule (fn2 (SleanNative.power y (SleanNative.succ x))) (fn2 (SleanNative.mul (SleanNative.power y x) y)) (typ2 nty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  beqZZ := by
    have hr := h (`NativeRules.beqZZ, mkRule (SleanNative.beq (natSem 0) (natSem 0)) (boolSem true) bty) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  beqZS := by
    have hr := h (`NativeRules.beqZS, mkRule (fn1 (SleanNative.beq (natSem 0) (SleanNative.succ x))) (fn1 (boolSem false)) (typ1 bty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  beqSZ := by
    have hr := h (`NativeRules.beqSZ, mkRule (fn1 (SleanNative.beq (SleanNative.succ x) (natSem 0))) (fn1 (boolSem false)) (typ1 bty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  beqSS := by
    have hr := h (`NativeRules.beqSS, mkRule (fn2 (SleanNative.beq (SleanNative.succ y) (SleanNative.succ x))) (fn2 (SleanNative.beq y x)) (typ2 bty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  bleZ := by
    have hr := h (`NativeRules.bleZ, mkRule (fn1 (SleanNative.ble (natSem 0) x)) (fn1 (boolSem true)) (typ1 bty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  bleSZ := by
    have hr := h (`NativeRules.bleSZ, mkRule (fn1 (SleanNative.ble (SleanNative.succ x) (natSem 0))) (fn1 (boolSem false)) (typ1 bty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
  bleSS := by
    have hr := h (`NativeRules.bleSS, mkRule (fn2 (SleanNative.ble (SleanNative.succ y) (SleanNative.succ x))) (fn2 (SleanNative.ble y x)) (typ2 bty)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls := []) hr (by simp) rfl
#print axioms fromFinite
end SleanAuthority
