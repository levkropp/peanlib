import FormModel
open Lean4Lean CompactDependent PermitsModel SubModel FormModel
namespace FormAuthority
variable {env : VEnv} {U : Nat} {G : List VExpr}
def type0 : VExpr := .sort (.succ .zero)
structure Sig (env:VEnv) where
  old : SubAuthority.Sig env
  form : env.constants `Peanis.Form = some ⟨0,type0⟩
  formBot : env.constants `Peanis.Form.bot = some ⟨0,F⟩
  formEq : env.constants `Peanis.Form.eq = some ⟨0,(arr T (arr T F))⟩
  formMem : env.constants `Peanis.Form.mem = some ⟨0,(arr T (arr N F))⟩
  formImp : env.constants `Peanis.Form.imp = some ⟨0,(arr F (arr F F))⟩
  formAllN : env.constants `Peanis.Form.allN = some ⟨0,(arr F F)⟩
  formAllS : env.constants `Peanis.Form.allS = some ⟨0,(arr F F)⟩
  set : env.constants `Peanis.Sub.set = some ⟨0,(arr S (arr N N))⟩
  formSub : env.constants `Peanis.Form.sub = some ⟨0,(arr S (arr F F))⟩
  atN : env.constants `Peanis.Form.atN = some ⟨0,(arr F (arr T F))⟩
  neg : env.constants `Peanis.Form.neg = some ⟨0,(arr F F)⟩
theorem Sig.formTy (sig : Sig env) : env.HasType U G (c `Peanis.Form) type0 := PermitsAuthority.tc _ _ sig.form rfl
theorem Sig.formBotTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.bot) F := PermitsAuthority.tc _ _ sig.formBot rfl
theorem Sig.formEqTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.eq) (arr T (arr T F)) := PermitsAuthority.tc _ _ sig.formEq rfl
theorem Sig.formMemTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.mem) (arr T (arr N F)) := PermitsAuthority.tc _ _ sig.formMem rfl
theorem Sig.formImpTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.imp) (arr F (arr F F)) := PermitsAuthority.tc _ _ sig.formImp rfl
theorem Sig.formAllNTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.allN) (arr F F) := PermitsAuthority.tc _ _ sig.formAllN rfl
theorem Sig.formAllSTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.allS) (arr F F) := PermitsAuthority.tc _ _ sig.formAllS rfl
theorem Sig.setTy (sig : Sig env) : env.HasType U G (c `Peanis.Sub.set) (arr S (arr N N)) := PermitsAuthority.tc _ _ sig.set rfl
theorem Sig.formSubTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.sub) (arr S (arr F F)) := PermitsAuthority.tc _ _ sig.formSub rfl
theorem Sig.atNTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.atN) (arr F (arr T F)) := PermitsAuthority.tc _ _ sig.atN rfl
theorem Sig.negTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.neg) (arr F F) := PermitsAuthority.tc _ _ sig.neg rfl
theorem Sig.formAllNApp (sig : Sig env) (ha : env.HasType U G a F) : env.HasType U G (app1 `Peanis.Form.allN a) F := .appDF sig.formAllNTy ha
theorem Sig.formAllSApp (sig : Sig env) (ha : env.HasType U G a F) : env.HasType U G (app1 `Peanis.Form.allS a) F := .appDF sig.formAllSTy ha
theorem Sig.negApp (sig : Sig env) (ha : env.HasType U G a F) : env.HasType U G (app1 `Peanis.Form.neg a) F := .appDF sig.negTy ha
theorem Sig.formEqApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b T) : env.HasType U G (app2 `Peanis.Form.eq a b) F := .appDF (.appDF sig.formEqTy ha) hb
theorem Sig.formMemApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b N) : env.HasType U G (app2 `Peanis.Form.mem a b) F := .appDF (.appDF sig.formMemTy ha) hb
theorem Sig.formImpApp (sig : Sig env) (ha : env.HasType U G a F) (hb : env.HasType U G b F) : env.HasType U G (app2 `Peanis.Form.imp a b) F := .appDF (.appDF sig.formImpTy ha) hb
theorem Sig.setApp (sig : Sig env) (ha : env.HasType U G a S) (hb : env.HasType U G b N) : env.HasType U G (app2 `Peanis.Sub.set a b) N := .appDF (.appDF sig.setTy ha) hb
theorem Sig.formSubApp (sig : Sig env) (ha : env.HasType U G a S) (hb : env.HasType U G b F) : env.HasType U G (app2 `Peanis.Form.sub a b) F := .appDF (.appDF sig.formSubTy ha) hb
theorem Sig.atNApp (sig : Sig env) (ha : env.HasType U G a F) (hb : env.HasType U G b T) : env.HasType U G (app2 `Peanis.Form.atN a b) F := .appDF (.appDF sig.atNTy ha) hb

theorem Sig.formSemTy (sig : Sig env) (f:Form) : env.HasType U G (formSem f) F := by
  induction f with
  | bot => exact sig.formBotTy
  | eq a b=>exact sig.formEqApp (sig.old.termSemTy a) (sig.old.termSemTy b)
  | mem a n=>exact sig.formMemApp (sig.old.termSemTy a) (sig.old.numSemTy n)
  | imp a b ih1 ih2=>exact sig.formImpApp ih1 ih2
  | allN a ih=>exact sig.formAllNApp ih
  | allS a ih=>exact sig.formAllSApp ih
structure ClosedRules (env : VEnv) (U:Nat) (G:List VExpr) where
  setBase : env.IsDefEq U G (fn2 T N (setAt (baseSub v1) v0)) (fn2 T N v0) (arr T (arr N N))
  setLiftN : env.IsDefEq U G (fn2 S N (setAt (SubModel.liftN v1) v0)) (fn2 S N (setAt v1 v0)) (arr S (arr N N))
  setLiftSZ : env.IsDefEq U G (fn1 S (setAt (SubModel.liftS v0) (natSem 0))) (fn1 S (natSem 0)) (arr S N)
  setLiftSS : env.IsDefEq U G (fn2 S N (setAt (SubModel.liftS v1) (app1 `Nat.succ v0))) (fn2 S N (app1 `Nat.succ (setAt v1 v0))) (arr S (arr N N))
  subBot : env.IsDefEq U G (fn1 S (formSubE v0 (c `Peanis.Form.bot))) (fn1 S (c `Peanis.Form.bot)) (arr S F)
  subEq : env.IsDefEq U G (fn3 S T T (formSubE v2 (app2 `Peanis.Form.eq v1 v0))) (fn3 S T T (app2 `Peanis.Form.eq (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T F)))
  subMem : env.IsDefEq U G (fn3 S T N (formSubE v2 (app2 `Peanis.Form.mem v1 v0))) (fn3 S T N (app2 `Peanis.Form.mem (subT v2 v1) (setAt v2 v0))) (arr S (arr T (arr N F)))
  subImp : env.IsDefEq U G (fn3 S F F (formSubE v2 (app2 `Peanis.Form.imp v1 v0))) (fn3 S F F (app2 `Peanis.Form.imp (formSubE v2 v1) (formSubE v2 v0))) (arr S (arr F (arr F F)))
  subAllN : env.IsDefEq U G (fn2 S F (formSubE v1 (app1 `Peanis.Form.allN v0))) (fn2 S F (app1 `Peanis.Form.allN (formSubE (SubModel.liftN v1) v0))) (arr S (arr F F))
  subAllS : env.IsDefEq U G (fn2 S F (formSubE v1 (app1 `Peanis.Form.allS v0))) (fn2 S F (app1 `Peanis.Form.allS (formSubE (SubModel.liftS v1) v0))) (arr S (arr F F))
  atN : env.IsDefEq U G (fn2 F T (atNE v1 v0)) (fn2 F T (formSubE (baseSub v0) v1)) (arr F (arr T F))
  neg : env.IsDefEq U G (fn1 F (negE v0)) (fn1 F (app2 `Peanis.Form.imp v0 (c `Peanis.Form.bot))) (arr F F)
def mkRule (l r t:VExpr) : VDefEq := ⟨0,l,r,t⟩
def finiteRules : List (Name×VDefEq) := [
  (`FormRules.setBase,mkRule (fn2 T N (setAt (baseSub v1) v0)) (fn2 T N v0) (arr T (arr N N))),
  (`FormRules.setLiftN,mkRule (fn2 S N (setAt (SubModel.liftN v1) v0)) (fn2 S N (setAt v1 v0)) (arr S (arr N N))),
  (`FormRules.setLiftSZ,mkRule (fn1 S (setAt (SubModel.liftS v0) (natSem 0))) (fn1 S (natSem 0)) (arr S N)),
  (`FormRules.setLiftSS,mkRule (fn2 S N (setAt (SubModel.liftS v1) (app1 `Nat.succ v0))) (fn2 S N (app1 `Nat.succ (setAt v1 v0))) (arr S (arr N N))),
  (`FormRules.subBot,mkRule (fn1 S (formSubE v0 (c `Peanis.Form.bot))) (fn1 S (c `Peanis.Form.bot)) (arr S F)),
  (`FormRules.subEq,mkRule (fn3 S T T (formSubE v2 (app2 `Peanis.Form.eq v1 v0))) (fn3 S T T (app2 `Peanis.Form.eq (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T F)))),
  (`FormRules.subMem,mkRule (fn3 S T N (formSubE v2 (app2 `Peanis.Form.mem v1 v0))) (fn3 S T N (app2 `Peanis.Form.mem (subT v2 v1) (setAt v2 v0))) (arr S (arr T (arr N F)))),
  (`FormRules.subImp,mkRule (fn3 S F F (formSubE v2 (app2 `Peanis.Form.imp v1 v0))) (fn3 S F F (app2 `Peanis.Form.imp (formSubE v2 v1) (formSubE v2 v0))) (arr S (arr F (arr F F)))),
  (`FormRules.subAllN,mkRule (fn2 S F (formSubE v1 (app1 `Peanis.Form.allN v0))) (fn2 S F (app1 `Peanis.Form.allN (formSubE (SubModel.liftN v1) v0))) (arr S (arr F F))),
  (`FormRules.subAllS,mkRule (fn2 S F (formSubE v1 (app1 `Peanis.Form.allS v0))) (fn2 S F (app1 `Peanis.Form.allS (formSubE (SubModel.liftS v1) v0))) (arr S (arr F F))),
  (`FormRules.atN,mkRule (fn2 F T (atNE v1 v0)) (fn2 F T (formSubE (baseSub v0) v1)) (arr F (arr T F))),
  (`FormRules.neg,mkRule (fn1 F (negE v0)) (fn1 F (app2 `Peanis.Form.imp v0 (c `Peanis.Form.bot))) (arr F F))
]
theorem closedRules (h : ∀ r ∈ finiteRules, env.defeqs r.2) : ClosedRules env U G where
  setBase := by
    have hr := h (`FormRules.setBase,mkRule (fn2 T N (setAt (baseSub v1) v0)) (fn2 T N v0) (arr T (arr N N))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  setLiftN := by
    have hr := h (`FormRules.setLiftN,mkRule (fn2 S N (setAt (SubModel.liftN v1) v0)) (fn2 S N (setAt v1 v0)) (arr S (arr N N))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  setLiftSZ := by
    have hr := h (`FormRules.setLiftSZ,mkRule (fn1 S (setAt (SubModel.liftS v0) (natSem 0))) (fn1 S (natSem 0)) (arr S N)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  setLiftSS := by
    have hr := h (`FormRules.setLiftSS,mkRule (fn2 S N (setAt (SubModel.liftS v1) (app1 `Nat.succ v0))) (fn2 S N (app1 `Nat.succ (setAt v1 v0))) (arr S (arr N N))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subBot := by
    have hr := h (`FormRules.subBot,mkRule (fn1 S (formSubE v0 (c `Peanis.Form.bot))) (fn1 S (c `Peanis.Form.bot)) (arr S F)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subEq := by
    have hr := h (`FormRules.subEq,mkRule (fn3 S T T (formSubE v2 (app2 `Peanis.Form.eq v1 v0))) (fn3 S T T (app2 `Peanis.Form.eq (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T F)))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subMem := by
    have hr := h (`FormRules.subMem,mkRule (fn3 S T N (formSubE v2 (app2 `Peanis.Form.mem v1 v0))) (fn3 S T N (app2 `Peanis.Form.mem (subT v2 v1) (setAt v2 v0))) (arr S (arr T (arr N F)))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subImp := by
    have hr := h (`FormRules.subImp,mkRule (fn3 S F F (formSubE v2 (app2 `Peanis.Form.imp v1 v0))) (fn3 S F F (app2 `Peanis.Form.imp (formSubE v2 v1) (formSubE v2 v0))) (arr S (arr F (arr F F)))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subAllN := by
    have hr := h (`FormRules.subAllN,mkRule (fn2 S F (formSubE v1 (app1 `Peanis.Form.allN v0))) (fn2 S F (app1 `Peanis.Form.allN (formSubE (SubModel.liftN v1) v0))) (arr S (arr F F))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subAllS := by
    have hr := h (`FormRules.subAllS,mkRule (fn2 S F (formSubE v1 (app1 `Peanis.Form.allS v0))) (fn2 S F (app1 `Peanis.Form.allS (formSubE (SubModel.liftS v1) v0))) (arr S (arr F F))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  atN := by
    have hr := h (`FormRules.atN,mkRule (fn2 F T (atNE v1 v0)) (fn2 F T (formSubE (baseSub v0) v1)) (arr F (arr T F))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  neg := by
    have hr := h (`FormRules.neg,mkRule (fn1 F (negE v0)) (fn1 F (app2 `Peanis.Form.imp v0 (c `Peanis.Form.bot))) (arr F F)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
structure Instances (env:VEnv) (U:Nat) (G:List VExpr) where
  setBase : ∀ t n, env.IsDefEq U G (setAt (baseSub (termSem t)) (natSem n)) (natSem n) N
  setLiftN : ∀ s n, env.IsDefEq U G (setAt (SubModel.liftN (subSem s)) (natSem n)) (setAt (subSem s) (natSem n)) N
  setLiftSZ : ∀ s, env.IsDefEq U G (setAt (SubModel.liftS (subSem s)) (natSem 0)) (natSem 0) N
  setLiftSS : ∀ s n, env.IsDefEq U G (setAt (SubModel.liftS (subSem s)) (app1 `Nat.succ (natSem n))) (app1 `Nat.succ (setAt (subSem s) (natSem n))) N
  subBot : ∀ s, env.IsDefEq U G (formSubE (subSem s) (c `Peanis.Form.bot)) (c `Peanis.Form.bot) F
  subEq : ∀ s a b, env.IsDefEq U G (formSubE (subSem s) (app2 `Peanis.Form.eq (termSem a) (termSem b))) (app2 `Peanis.Form.eq (subT (subSem s) (termSem a)) (subT (subSem s) (termSem b))) F
  subMem : ∀ s a i, env.IsDefEq U G (formSubE (subSem s) (app2 `Peanis.Form.mem (termSem a) (natSem i))) (app2 `Peanis.Form.mem (subT (subSem s) (termSem a)) (setAt (subSem s) (natSem i))) F
  subImp : ∀ s a b, env.IsDefEq U G (formSubE (subSem s) (app2 `Peanis.Form.imp (formSem a) (formSem b))) (app2 `Peanis.Form.imp (formSubE (subSem s) (formSem a)) (formSubE (subSem s) (formSem b))) F
  subAllN : ∀ s f, env.IsDefEq U G (formSubE (subSem s) (app1 `Peanis.Form.allN (formSem f))) (app1 `Peanis.Form.allN (formSubE (SubModel.liftN (subSem s)) (formSem f))) F
  subAllS : ∀ s f, env.IsDefEq U G (formSubE (subSem s) (app1 `Peanis.Form.allS (formSem f))) (app1 `Peanis.Form.allS (formSubE (SubModel.liftS (subSem s)) (formSem f))) F
  atN : ∀ f t, env.IsDefEq U G (atNE (formSem f) (termSem t)) (formSubE (baseSub (termSem t)) (formSem f)) F
  neg : ∀ f, env.IsDefEq U G (negE (formSem f)) (app2 `Peanis.Form.imp (formSem f) (c `Peanis.Form.bot)) F
theorem instances (henv:env.Ordered) (sig:Sig env) (hs:ClosedRules env U G) : Instances env U G where
  setBase := fun t n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Term `Nat `Nat (setAt (baseSub v1) v0) v0 (termSem t) (natSem n) sig.old.natTy hs.setBase (sig.setApp (sig.old.baseSubApp (SubAuthority.v1Ty `Peanis.Term `Nat)) (SubAuthority.v0Ty `Nat)) (SubAuthority.v0Ty `Nat) (sig.old.termSemTy t) (sig.old.numSemTy n)
  setLiftN := fun s n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Nat `Nat (setAt (SubModel.liftN v1) v0) (setAt v1 v0) (subSem s) (natSem n) sig.old.natTy hs.setLiftN (sig.setApp (sig.old.liftNumApp (SubAuthority.v1Ty `Peanis.Sub `Nat)) (SubAuthority.v0Ty `Nat)) (sig.setApp (SubAuthority.v1Ty `Peanis.Sub `Nat) (SubAuthority.v0Ty `Nat)) (sig.old.subSemTy s) (sig.old.numSemTy n)
  setLiftSZ := fun s => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst1 S N (setAt (SubModel.liftS v0) (natSem 0)) (natSem 0) (subSem s) hs.setLiftSZ (sig.setApp (sig.old.liftSetApp (SubAuthority.v0Ty `Peanis.Sub)) (sig.old.numSemTy 0)) (sig.old.numSemTy 0) (sig.old.subSemTy s)
  setLiftSS := fun s n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Nat `Nat (setAt (SubModel.liftS v1) (app1 `Nat.succ v0)) (app1 `Nat.succ (setAt v1 v0)) (subSem s) (natSem n) sig.old.natTy hs.setLiftSS (sig.setApp (sig.old.liftSetApp (SubAuthority.v1Ty `Peanis.Sub `Nat)) (sig.old.natSuccApp (SubAuthority.v0Ty `Nat))) (sig.old.natSuccApp (sig.setApp (SubAuthority.v1Ty `Peanis.Sub `Nat) (SubAuthority.v0Ty `Nat))) (sig.old.subSemTy s) (sig.old.numSemTy n)
  subBot := fun s => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst1 S F (formSubE v0 (c `Peanis.Form.bot)) (c `Peanis.Form.bot) (subSem s) hs.subBot (sig.formSubApp (SubAuthority.v0Ty `Peanis.Sub) sig.formBotTy) sig.formBotTy (sig.old.subSemTy s)
  subEq := fun s a b => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst3 henv `Peanis.Sub `Peanis.Term `Peanis.Term `Peanis.Form (formSubE v2 (app2 `Peanis.Form.eq v1 v0)) (app2 `Peanis.Form.eq (subT v2 v1) (subT v2 v0)) (subSem s) (termSem a) (termSem b) sig.old.termTy sig.old.termTy sig.old.termTy hs.subEq (sig.formSubApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (sig.formEqApp (SubAuthority.v1Ty `Peanis.Term `Peanis.Term) (SubAuthority.v0Ty `Peanis.Term))) (sig.formEqApp (sig.old.subTApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (SubAuthority.v1Ty `Peanis.Term `Peanis.Term)) (sig.old.subTApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (SubAuthority.v0Ty `Peanis.Term))) (sig.old.subSemTy s) (sig.old.termSemTy a) (sig.old.termSemTy b)
  subMem := fun s a i => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst3 henv `Peanis.Sub `Peanis.Term `Nat `Peanis.Form (formSubE v2 (app2 `Peanis.Form.mem v1 v0)) (app2 `Peanis.Form.mem (subT v2 v1) (setAt v2 v0)) (subSem s) (termSem a) (natSem i) sig.old.termTy sig.old.natTy sig.old.natTy hs.subMem (sig.formSubApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Term `Nat) (sig.formMemApp (SubAuthority.v1Ty `Peanis.Term `Nat) (SubAuthority.v0Ty `Nat))) (sig.formMemApp (sig.old.subTApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Term `Nat) (SubAuthority.v1Ty `Peanis.Term `Nat)) (sig.setApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Term `Nat) (SubAuthority.v0Ty `Nat))) (sig.old.subSemTy s) (sig.old.termSemTy a) (sig.old.numSemTy i)
  subImp := fun s a b => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst3 henv `Peanis.Sub `Peanis.Form `Peanis.Form `Peanis.Form (formSubE v2 (app2 `Peanis.Form.imp v1 v0)) (app2 `Peanis.Form.imp (formSubE v2 v1) (formSubE v2 v0)) (subSem s) (formSem a) (formSem b) sig.formTy sig.formTy sig.formTy hs.subImp (sig.formSubApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Form `Peanis.Form) (sig.formImpApp (SubAuthority.v1Ty `Peanis.Form `Peanis.Form) (SubAuthority.v0Ty `Peanis.Form))) (sig.formImpApp (sig.formSubApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Form `Peanis.Form) (SubAuthority.v1Ty `Peanis.Form `Peanis.Form)) (sig.formSubApp (SubAuthority.v2Ty `Peanis.Sub `Peanis.Form `Peanis.Form) (SubAuthority.v0Ty `Peanis.Form))) (sig.old.subSemTy s) (sig.formSemTy a) (sig.formSemTy b)
  subAllN := fun s f => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Peanis.Form `Peanis.Form (formSubE v1 (app1 `Peanis.Form.allN v0)) (app1 `Peanis.Form.allN (formSubE (SubModel.liftN v1) v0)) (subSem s) (formSem f) sig.formTy hs.subAllN (sig.formSubApp (SubAuthority.v1Ty `Peanis.Sub `Peanis.Form) (sig.formAllNApp (SubAuthority.v0Ty `Peanis.Form))) (sig.formAllNApp (sig.formSubApp (sig.old.liftNumApp (SubAuthority.v1Ty `Peanis.Sub `Peanis.Form)) (SubAuthority.v0Ty `Peanis.Form))) (sig.old.subSemTy s) (sig.formSemTy f)
  subAllS := fun s f => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Peanis.Form `Peanis.Form (formSubE v1 (app1 `Peanis.Form.allS v0)) (app1 `Peanis.Form.allS (formSubE (SubModel.liftS v1) v0)) (subSem s) (formSem f) sig.formTy hs.subAllS (sig.formSubApp (SubAuthority.v1Ty `Peanis.Sub `Peanis.Form) (sig.formAllSApp (SubAuthority.v0Ty `Peanis.Form))) (sig.formAllSApp (sig.formSubApp (sig.old.liftSetApp (SubAuthority.v1Ty `Peanis.Sub `Peanis.Form)) (SubAuthority.v0Ty `Peanis.Form))) (sig.old.subSemTy s) (sig.formSemTy f)
  atN := fun f t => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Form `Peanis.Term `Peanis.Form (atNE v1 v0) (formSubE (baseSub v0) v1) (formSem f) (termSem t) sig.old.termTy hs.atN (sig.atNApp (SubAuthority.v1Ty `Peanis.Form `Peanis.Term) (SubAuthority.v0Ty `Peanis.Term)) (sig.formSubApp (sig.old.baseSubApp (SubAuthority.v0Ty `Peanis.Term)) (SubAuthority.v1Ty `Peanis.Form `Peanis.Term)) (sig.formSemTy f) (sig.old.termSemTy t)
  neg := fun f => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,F,app1,app2,baseSub,pushT,idN,SubModel.liftN,SubModel.liftS,numAt,numFn,subT,setAt,formSubE,atNE,negE,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,PermitsAuthority.formSem_lift,PermitsAuthority.formSem_inst,subSem_lift,subSem_inst] using inst1 F F (negE v0) (app2 `Peanis.Form.imp v0 (c `Peanis.Form.bot)) (formSem f) hs.neg (sig.negApp (SubAuthority.v0Ty `Peanis.Form)) (sig.formImpApp (SubAuthority.v0Ty `Peanis.Form) sig.formBotTy) (sig.formSemTy f)
#print axioms closedRules
#print axioms instances
end FormAuthority
