import SubModel
open Lean4Lean CompactDependent PermitsModel SubModel
namespace SubAuthority
variable {env : VEnv} {U : Nat} {G : List VExpr}
def type0 : VExpr := .sort (.succ .zero)
def pushType : VExpr := .forallE type0 (.forallE (.bvar 0) (.forallE (.forallE N (.bvar 2)) (.forallE N (.bvar 3))))
def idType : VExpr := .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))
structure Sig (env : VEnv) where
  nat : env.constants `Nat = some ⟨0,type0⟩
  term : env.constants `Peanis.Term = some ⟨0,type0⟩
  sub : env.constants `Peanis.Sub = some ⟨0,type0⟩
  natZero : env.constants `Nat.zero = some ⟨0,N⟩
  natSucc : env.constants `Nat.succ = some ⟨0,(arr N N)⟩
  termVar : env.constants `Peanis.Term.var = some ⟨0,(arr N T)⟩
  termZero : env.constants `Peanis.Term.zero = some ⟨0,T⟩
  termSucc : env.constants `Peanis.Term.succ = some ⟨0,(arr T T)⟩
  termAdd : env.constants `Peanis.Term.add = some ⟨0,(arr T (arr T T))⟩
  termMul : env.constants `Peanis.Term.mul = some ⟨0,(arr T (arr T T))⟩
  subMk : env.constants `Peanis.Sub.mk = some ⟨0,(arr (arr N T) (arr (arr N N) S))⟩
  num : env.constants `Peanis.Sub.num = some ⟨0,(arr S (arr N T))⟩
  liftNum : env.constants `Peanis.Sub.liftN = some ⟨0,(arr S S)⟩
  liftSet : env.constants `Peanis.Sub.liftS = some ⟨0,(arr S S)⟩
  termSub : env.constants `Peanis.Term.sub = some ⟨0,(arr (arr N T) (arr T T))⟩
  termUp : env.constants `Peanis.Term.up = some ⟨0,(arr T T)⟩
  push : env.constants `Peanis.push = some ⟨0,pushType⟩
  ident : env.constants `id = some ⟨1,idType⟩
theorem v0Ty (n : Name) : env.HasType U (c n::G) v0 (c n) := .bvar .zero
theorem v1Ty (a d : Name) : env.HasType U (c d::c a::G) v1 (c a) := .bvar (.succ .zero)
theorem v2Ty (a d e : Name) : env.HasType U (c e::c d::c a::G) v2 (c a) := .bvar (.succ (.succ .zero))
theorem Sig.natTy (sig : Sig env) : env.HasType U G (c `Nat) type0 := PermitsAuthority.tc _ _ sig.nat rfl
theorem Sig.termTy (sig : Sig env) : env.HasType U G (c `Peanis.Term) type0 := PermitsAuthority.tc _ _ sig.term rfl
theorem Sig.subTy (sig : Sig env) : env.HasType U G (c `Peanis.Sub) type0 := PermitsAuthority.tc _ _ sig.sub rfl
theorem Sig.natZeroTy (sig : Sig env) : env.HasType U G (c `Nat.zero) N := PermitsAuthority.tc _ _ sig.natZero rfl
theorem Sig.natSuccTy (sig : Sig env) : env.HasType U G (c `Nat.succ) (arr N N) := PermitsAuthority.tc _ _ sig.natSucc rfl
theorem Sig.termVarTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.var) (arr N T) := PermitsAuthority.tc _ _ sig.termVar rfl
theorem Sig.termZeroTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.zero) T := PermitsAuthority.tc _ _ sig.termZero rfl
theorem Sig.termSuccTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.succ) (arr T T) := PermitsAuthority.tc _ _ sig.termSucc rfl
theorem Sig.termAddTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.add) (arr T (arr T T)) := PermitsAuthority.tc _ _ sig.termAdd rfl
theorem Sig.termMulTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.mul) (arr T (arr T T)) := PermitsAuthority.tc _ _ sig.termMul rfl
theorem Sig.subMkTy (sig : Sig env) : env.HasType U G (c `Peanis.Sub.mk) (arr (arr N T) (arr (arr N N) S)) := PermitsAuthority.tc _ _ sig.subMk rfl
theorem Sig.numTy (sig : Sig env) : env.HasType U G (c `Peanis.Sub.num) (arr S (arr N T)) := PermitsAuthority.tc _ _ sig.num rfl
theorem Sig.liftNumTy (sig : Sig env) : env.HasType U G (c `Peanis.Sub.liftN) (arr S S) := PermitsAuthority.tc _ _ sig.liftNum rfl
theorem Sig.liftSetTy (sig : Sig env) : env.HasType U G (c `Peanis.Sub.liftS) (arr S S) := PermitsAuthority.tc _ _ sig.liftSet rfl
theorem Sig.termSubTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.sub) (arr (arr N T) (arr T T)) := PermitsAuthority.tc _ _ sig.termSub rfl
theorem Sig.termUpTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.up) (arr T T) := PermitsAuthority.tc _ _ sig.termUp rfl
theorem Sig.pushTy (sig : Sig env) : env.HasType U G (c `Peanis.push) pushType := PermitsAuthority.tc _ _ sig.push rfl
theorem Sig.natSuccApp (sig : Sig env) (ha : env.HasType U G a N) : env.HasType U G (app1 `Nat.succ a) N := .appDF sig.natSuccTy ha
theorem Sig.termVarApp (sig : Sig env) (ha : env.HasType U G a N) : env.HasType U G (app1 `Peanis.Term.var a) T := .appDF sig.termVarTy ha
theorem Sig.termSuccApp (sig : Sig env) (ha : env.HasType U G a T) : env.HasType U G (app1 `Peanis.Term.succ a) T := .appDF sig.termSuccTy ha
theorem Sig.termUpApp (sig : Sig env) (ha : env.HasType U G a T) : env.HasType U G (app1 `Peanis.Term.up a) T := .appDF sig.termUpTy ha
theorem Sig.liftNumApp (sig : Sig env) (ha : env.HasType U G a S) : env.HasType U G (app1 `Peanis.Sub.liftN a) S := .appDF sig.liftNumTy ha
theorem Sig.liftSetApp (sig : Sig env) (ha : env.HasType U G a S) : env.HasType U G (app1 `Peanis.Sub.liftS a) S := .appDF sig.liftSetTy ha
theorem Sig.numApp (sig : Sig env) (ha : env.HasType U G a S) : env.HasType U G (app1 `Peanis.Sub.num a) (arr N T) := .appDF sig.numTy ha
theorem Sig.termAddApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b T) : env.HasType U G (app2 `Peanis.Term.add a b) T := .appDF (.appDF sig.termAddTy ha) hb
theorem Sig.termMulApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b T) : env.HasType U G (app2 `Peanis.Term.mul a b) T := .appDF (.appDF sig.termMulTy ha) hb

theorem Sig.numAtApp (sig : Sig env) (hs : env.HasType U G s S) (hn : env.HasType U G n N) :
    env.HasType U G (numAt s n) T := .appDF (sig.numApp hs) hn
theorem Sig.subTApp (sig : Sig env) (hs : env.HasType U G s S) (ht : env.HasType U G t T) :
    env.HasType U G (subT s t) T := .appDF (.appDF sig.termSubTy (sig.numApp hs)) ht
theorem Sig.pushTApp (sig : Sig env) (ht : env.HasType U G t T) :
    env.HasType U G (pushT t) (arr N T) := by
  have h : env.HasType U G (app1 `Peanis.push T) (arr T (arr (arr N T) (arr N T))) := .appDF sig.pushTy sig.termTy
  exact .appDF (.appDF h ht) sig.termVarTy
theorem Sig.idNTy (sig : Sig env) : env.HasType U G idN (arr N N) := by
  have h : env.HasType U G (.const `id [.succ .zero]) (arr type0 (.forallE (.bvar 0) (.bvar 1))) :=
    .constDF sig.ident (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons rfl .nil)
  exact .appDF h sig.natTy
theorem Sig.baseSubApp (sig : Sig env) (ht : env.HasType U G t T) :
    env.HasType U G (baseSub t) S :=
  .appDF (.appDF sig.subMkTy (sig.pushTApp ht)) sig.idNTy
theorem Sig.numSemTy (sig : Sig env) (n:Nat) : env.HasType U G (natSem n) N := by
  induction n with
  | zero=>exact sig.natZeroTy
  | succ n ih=>exact sig.natSuccApp ih
theorem Sig.termSemTy (sig : Sig env) (t : Term) : env.HasType U G (termSem t) T := by
  induction t with
  | zero=>exact sig.termZeroTy
  | var n=>exact sig.termVarApp (sig.numSemTy n)
  | succ _ ih=>exact sig.termSuccApp ih
  | add _ _ ih1 ih2=>exact sig.termAddApp ih1 ih2
  | mul _ _ ih1 ih2=>exact sig.termMulApp ih1 ih2
theorem Sig.subSemTy (sig : Sig env) (s : SubData) : env.HasType U G (subSem s) S := by
  induction s with
  | single t=>exact sig.baseSubApp (sig.termSemTy t)
  | liftNum s ih=>exact sig.liftNumApp ih
  | liftSet s ih=>exact sig.liftSetApp ih
structure ClosedRules (env : VEnv) (U : Nat) (G : List VExpr) where
  baseZ : env.IsDefEq U G (fn1 T (numAt (baseSub v0) (natSem 0))) (fn1 T v0) (arr T T)
  baseS : env.IsDefEq U G (fn2 T N (numAt (baseSub v1) (app1 `Nat.succ v0))) (fn2 T N (app1 `Peanis.Term.var v0)) (arr T (arr N T))
  liftZ : env.IsDefEq U G (fn1 S (numAt (SubModel.liftN v0) (natSem 0))) (fn1 S (app1 `Peanis.Term.var (natSem 0))) (arr S T)
  liftS : env.IsDefEq U G (fn2 S N (numAt (SubModel.liftN v1) (app1 `Nat.succ v0))) (fn2 S N (upT (numAt v1 v0))) (arr S (arr N T))
  liftSet : env.IsDefEq U G (fn2 S N (numAt (SubModel.liftS v1) v0)) (fn2 S N (numAt v1 v0)) (arr S (arr N T))
  upVar : env.IsDefEq U G (fn1 N (upT (app1 `Peanis.Term.var v0))) (fn1 N (app1 `Peanis.Term.var (app1 `Nat.succ v0))) (arr N T)
  upZero : env.IsDefEq U G (upT (c `Peanis.Term.zero)) (c `Peanis.Term.zero) T
  upSucc : env.IsDefEq U G (fn1 T (upT (app1 `Peanis.Term.succ v0))) (fn1 T (app1 `Peanis.Term.succ (upT v0))) (arr T T)
  upAdd : env.IsDefEq U G (fn2 T T (upT (app2 `Peanis.Term.add v1 v0))) (fn2 T T (app2 `Peanis.Term.add (upT v1) (upT v0))) (arr T (arr T T))
  upMul : env.IsDefEq U G (fn2 T T (upT (app2 `Peanis.Term.mul v1 v0))) (fn2 T T (app2 `Peanis.Term.mul (upT v1) (upT v0))) (arr T (arr T T))
  subVar : env.IsDefEq U G (fn2 S N (subT v1 (app1 `Peanis.Term.var v0))) (fn2 S N (numAt v1 v0)) (arr S (arr N T))
  subZero : env.IsDefEq U G (fn1 S (subT v0 (c `Peanis.Term.zero))) (fn1 S (c `Peanis.Term.zero)) (arr S T)
  subSucc : env.IsDefEq U G (fn2 S T (subT v1 (app1 `Peanis.Term.succ v0))) (fn2 S T (app1 `Peanis.Term.succ (subT v1 v0))) (arr S (arr T T))
  subAdd : env.IsDefEq U G (fn3 S T T (subT v2 (app2 `Peanis.Term.add v1 v0))) (fn3 S T T (app2 `Peanis.Term.add (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T T)))
  subMul : env.IsDefEq U G (fn3 S T T (subT v2 (app2 `Peanis.Term.mul v1 v0))) (fn3 S T T (app2 `Peanis.Term.mul (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T T)))
def mkRule (l r t:VExpr) : VDefEq := ⟨0,l,r,t⟩
def finiteRules : List (Name×VDefEq) := [
  (`SubRules.baseZ,mkRule (fn1 T (numAt (baseSub v0) (natSem 0))) (fn1 T v0) (arr T T)),
  (`SubRules.baseS,mkRule (fn2 T N (numAt (baseSub v1) (app1 `Nat.succ v0))) (fn2 T N (app1 `Peanis.Term.var v0)) (arr T (arr N T))),
  (`SubRules.liftZ,mkRule (fn1 S (numAt (SubModel.liftN v0) (natSem 0))) (fn1 S (app1 `Peanis.Term.var (natSem 0))) (arr S T)),
  (`SubRules.liftS,mkRule (fn2 S N (numAt (SubModel.liftN v1) (app1 `Nat.succ v0))) (fn2 S N (upT (numAt v1 v0))) (arr S (arr N T))),
  (`SubRules.liftSet,mkRule (fn2 S N (numAt (SubModel.liftS v1) v0)) (fn2 S N (numAt v1 v0)) (arr S (arr N T))),
  (`SubRules.upVar,mkRule (fn1 N (upT (app1 `Peanis.Term.var v0))) (fn1 N (app1 `Peanis.Term.var (app1 `Nat.succ v0))) (arr N T)),
  (`SubRules.upZero,mkRule (upT (c `Peanis.Term.zero)) (c `Peanis.Term.zero) T),
  (`SubRules.upSucc,mkRule (fn1 T (upT (app1 `Peanis.Term.succ v0))) (fn1 T (app1 `Peanis.Term.succ (upT v0))) (arr T T)),
  (`SubRules.upAdd,mkRule (fn2 T T (upT (app2 `Peanis.Term.add v1 v0))) (fn2 T T (app2 `Peanis.Term.add (upT v1) (upT v0))) (arr T (arr T T))),
  (`SubRules.upMul,mkRule (fn2 T T (upT (app2 `Peanis.Term.mul v1 v0))) (fn2 T T (app2 `Peanis.Term.mul (upT v1) (upT v0))) (arr T (arr T T))),
  (`SubRules.subVar,mkRule (fn2 S N (subT v1 (app1 `Peanis.Term.var v0))) (fn2 S N (numAt v1 v0)) (arr S (arr N T))),
  (`SubRules.subZero,mkRule (fn1 S (subT v0 (c `Peanis.Term.zero))) (fn1 S (c `Peanis.Term.zero)) (arr S T)),
  (`SubRules.subSucc,mkRule (fn2 S T (subT v1 (app1 `Peanis.Term.succ v0))) (fn2 S T (app1 `Peanis.Term.succ (subT v1 v0))) (arr S (arr T T))),
  (`SubRules.subAdd,mkRule (fn3 S T T (subT v2 (app2 `Peanis.Term.add v1 v0))) (fn3 S T T (app2 `Peanis.Term.add (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T T)))),
  (`SubRules.subMul,mkRule (fn3 S T T (subT v2 (app2 `Peanis.Term.mul v1 v0))) (fn3 S T T (app2 `Peanis.Term.mul (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T T))))
]
theorem closedRules (h : ∀ r ∈ finiteRules, env.defeqs r.2) : ClosedRules env U G where
  baseZ := by
    have hr := h (`SubRules.baseZ,mkRule (fn1 T (numAt (baseSub v0) (natSem 0))) (fn1 T v0) (arr T T)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  baseS := by
    have hr := h (`SubRules.baseS,mkRule (fn2 T N (numAt (baseSub v1) (app1 `Nat.succ v0))) (fn2 T N (app1 `Peanis.Term.var v0)) (arr T (arr N T))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  liftZ := by
    have hr := h (`SubRules.liftZ,mkRule (fn1 S (numAt (SubModel.liftN v0) (natSem 0))) (fn1 S (app1 `Peanis.Term.var (natSem 0))) (arr S T)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  liftS := by
    have hr := h (`SubRules.liftS,mkRule (fn2 S N (numAt (SubModel.liftN v1) (app1 `Nat.succ v0))) (fn2 S N (upT (numAt v1 v0))) (arr S (arr N T))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  liftSet := by
    have hr := h (`SubRules.liftSet,mkRule (fn2 S N (numAt (SubModel.liftS v1) v0)) (fn2 S N (numAt v1 v0)) (arr S (arr N T))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  upVar := by
    have hr := h (`SubRules.upVar,mkRule (fn1 N (upT (app1 `Peanis.Term.var v0))) (fn1 N (app1 `Peanis.Term.var (app1 `Nat.succ v0))) (arr N T)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  upZero := by
    have hr := h (`SubRules.upZero,mkRule (upT (c `Peanis.Term.zero)) (c `Peanis.Term.zero) T) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  upSucc := by
    have hr := h (`SubRules.upSucc,mkRule (fn1 T (upT (app1 `Peanis.Term.succ v0))) (fn1 T (app1 `Peanis.Term.succ (upT v0))) (arr T T)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  upAdd := by
    have hr := h (`SubRules.upAdd,mkRule (fn2 T T (upT (app2 `Peanis.Term.add v1 v0))) (fn2 T T (app2 `Peanis.Term.add (upT v1) (upT v0))) (arr T (arr T T))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  upMul := by
    have hr := h (`SubRules.upMul,mkRule (fn2 T T (upT (app2 `Peanis.Term.mul v1 v0))) (fn2 T T (app2 `Peanis.Term.mul (upT v1) (upT v0))) (arr T (arr T T))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subVar := by
    have hr := h (`SubRules.subVar,mkRule (fn2 S N (subT v1 (app1 `Peanis.Term.var v0))) (fn2 S N (numAt v1 v0)) (arr S (arr N T))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subZero := by
    have hr := h (`SubRules.subZero,mkRule (fn1 S (subT v0 (c `Peanis.Term.zero))) (fn1 S (c `Peanis.Term.zero)) (arr S T)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subSucc := by
    have hr := h (`SubRules.subSucc,mkRule (fn2 S T (subT v1 (app1 `Peanis.Term.succ v0))) (fn2 S T (app1 `Peanis.Term.succ (subT v1 v0))) (arr S (arr T T))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subAdd := by
    have hr := h (`SubRules.subAdd,mkRule (fn3 S T T (subT v2 (app2 `Peanis.Term.add v1 v0))) (fn3 S T T (app2 `Peanis.Term.add (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T T)))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  subMul := by
    have hr := h (`SubRules.subMul,mkRule (fn3 S T T (subT v2 (app2 `Peanis.Term.mul v1 v0))) (fn3 S T T (app2 `Peanis.Term.mul (subT v2 v1) (subT v2 v0))) (arr S (arr T (arr T T)))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
structure Instances (env : VEnv) (U : Nat) (G : List VExpr) where
  baseZ : ∀ t, env.IsDefEq U G (numAt (baseSub (termSem t)) (natSem 0)) (termSem t) T
  baseS : ∀ t n, env.IsDefEq U G (numAt (baseSub (termSem t)) (app1 `Nat.succ (natSem n))) (app1 `Peanis.Term.var (natSem n)) T
  liftZ : ∀ s, env.IsDefEq U G (numAt (SubModel.liftN (subSem s)) (natSem 0)) (app1 `Peanis.Term.var (natSem 0)) T
  liftS : ∀ s n, env.IsDefEq U G (numAt (SubModel.liftN (subSem s)) (app1 `Nat.succ (natSem n))) (upT (numAt (subSem s) (natSem n))) T
  liftSet : ∀ s n, env.IsDefEq U G (numAt (SubModel.liftS (subSem s)) (natSem n)) (numAt (subSem s) (natSem n)) T
  upVar : ∀ n, env.IsDefEq U G (upT (app1 `Peanis.Term.var (natSem n))) (app1 `Peanis.Term.var (app1 `Nat.succ (natSem n))) T
  upZero : env.IsDefEq U G (upT (c `Peanis.Term.zero)) (c `Peanis.Term.zero) T
  upSucc : ∀ t, env.IsDefEq U G (upT (app1 `Peanis.Term.succ (termSem t))) (app1 `Peanis.Term.succ (upT (termSem t))) T
  upAdd : ∀ t u, env.IsDefEq U G (upT (app2 `Peanis.Term.add (termSem t) (termSem u))) (app2 `Peanis.Term.add (upT (termSem t)) (upT (termSem u))) T
  upMul : ∀ t u, env.IsDefEq U G (upT (app2 `Peanis.Term.mul (termSem t) (termSem u))) (app2 `Peanis.Term.mul (upT (termSem t)) (upT (termSem u))) T
  subVar : ∀ s n, env.IsDefEq U G (subT (subSem s) (app1 `Peanis.Term.var (natSem n))) (numAt (subSem s) (natSem n)) T
  subZero : ∀ s, env.IsDefEq U G (subT (subSem s) (c `Peanis.Term.zero)) (c `Peanis.Term.zero) T
  subSucc : ∀ s t, env.IsDefEq U G (subT (subSem s) (app1 `Peanis.Term.succ (termSem t))) (app1 `Peanis.Term.succ (subT (subSem s) (termSem t))) T
  subAdd : ∀ s t u, env.IsDefEq U G (subT (subSem s) (app2 `Peanis.Term.add (termSem t) (termSem u))) (app2 `Peanis.Term.add (subT (subSem s) (termSem t)) (subT (subSem s) (termSem u))) T
  subMul : ∀ s t u, env.IsDefEq U G (subT (subSem s) (app2 `Peanis.Term.mul (termSem t) (termSem u))) (app2 `Peanis.Term.mul (subT (subSem s) (termSem t)) (subT (subSem s) (termSem u))) T
theorem instances (henv : env.Ordered) (sig : Sig env) (hs : ClosedRules env U G) : Instances env U G where
  baseZ := fun t => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst1 T T (numAt (baseSub v0) (natSem 0)) v0 (termSem t) hs.baseZ (sig.numAtApp (sig.baseSubApp (v0Ty `Peanis.Term)) (sig.numSemTy 0)) (v0Ty `Peanis.Term) (sig.termSemTy t)
  baseS := fun t n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Term `Nat `Peanis.Term (numAt (baseSub v1) (app1 `Nat.succ v0)) (app1 `Peanis.Term.var v0) (termSem t) (natSem n) sig.natTy hs.baseS (sig.numAtApp (sig.baseSubApp (v1Ty `Peanis.Term `Nat)) (sig.natSuccApp (v0Ty `Nat))) (sig.termVarApp (v0Ty `Nat)) (sig.termSemTy t) (sig.numSemTy n)
  liftZ := fun s => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst1 S T (numAt (SubModel.liftN v0) (natSem 0)) (app1 `Peanis.Term.var (natSem 0)) (subSem s) hs.liftZ (sig.numAtApp (sig.liftNumApp (v0Ty `Peanis.Sub)) (sig.numSemTy 0)) (sig.termVarApp (sig.numSemTy 0)) (sig.subSemTy s)
  liftS := fun s n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Nat `Peanis.Term (numAt (SubModel.liftN v1) (app1 `Nat.succ v0)) (upT (numAt v1 v0)) (subSem s) (natSem n) sig.natTy hs.liftS (sig.numAtApp (sig.liftNumApp (v1Ty `Peanis.Sub `Nat)) (sig.natSuccApp (v0Ty `Nat))) (sig.termUpApp (sig.numAtApp (v1Ty `Peanis.Sub `Nat) (v0Ty `Nat))) (sig.subSemTy s) (sig.numSemTy n)
  liftSet := fun s n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Nat `Peanis.Term (numAt (SubModel.liftS v1) v0) (numAt v1 v0) (subSem s) (natSem n) sig.natTy hs.liftSet (sig.numAtApp (sig.liftSetApp (v1Ty `Peanis.Sub `Nat)) (v0Ty `Nat)) (sig.numAtApp (v1Ty `Peanis.Sub `Nat) (v0Ty `Nat)) (sig.subSemTy s) (sig.numSemTy n)
  upVar := fun n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst1 N T (upT (app1 `Peanis.Term.var v0)) (app1 `Peanis.Term.var (app1 `Nat.succ v0)) (natSem n) hs.upVar (sig.termUpApp (sig.termVarApp (v0Ty `Nat))) (sig.termVarApp (sig.natSuccApp (v0Ty `Nat))) (sig.numSemTy n)
  upZero := hs.upZero
  upSucc := fun t => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst1 T T (upT (app1 `Peanis.Term.succ v0)) (app1 `Peanis.Term.succ (upT v0)) (termSem t) hs.upSucc (sig.termUpApp (sig.termSuccApp (v0Ty `Peanis.Term))) (sig.termSuccApp (sig.termUpApp (v0Ty `Peanis.Term))) (sig.termSemTy t)
  upAdd := fun t u => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Term `Peanis.Term `Peanis.Term (upT (app2 `Peanis.Term.add v1 v0)) (app2 `Peanis.Term.add (upT v1) (upT v0)) (termSem t) (termSem u) sig.termTy hs.upAdd (sig.termUpApp (sig.termAddApp (v1Ty `Peanis.Term `Peanis.Term) (v0Ty `Peanis.Term))) (sig.termAddApp (sig.termUpApp (v1Ty `Peanis.Term `Peanis.Term)) (sig.termUpApp (v0Ty `Peanis.Term))) (sig.termSemTy t) (sig.termSemTy u)
  upMul := fun t u => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Term `Peanis.Term `Peanis.Term (upT (app2 `Peanis.Term.mul v1 v0)) (app2 `Peanis.Term.mul (upT v1) (upT v0)) (termSem t) (termSem u) sig.termTy hs.upMul (sig.termUpApp (sig.termMulApp (v1Ty `Peanis.Term `Peanis.Term) (v0Ty `Peanis.Term))) (sig.termMulApp (sig.termUpApp (v1Ty `Peanis.Term `Peanis.Term)) (sig.termUpApp (v0Ty `Peanis.Term))) (sig.termSemTy t) (sig.termSemTy u)
  subVar := fun s n => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Nat `Peanis.Term (subT v1 (app1 `Peanis.Term.var v0)) (numAt v1 v0) (subSem s) (natSem n) sig.natTy hs.subVar (sig.subTApp (v1Ty `Peanis.Sub `Nat) (sig.termVarApp (v0Ty `Nat))) (sig.numAtApp (v1Ty `Peanis.Sub `Nat) (v0Ty `Nat)) (sig.subSemTy s) (sig.numSemTy n)
  subZero := fun s => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst1 S T (subT v0 (c `Peanis.Term.zero)) (c `Peanis.Term.zero) (subSem s) hs.subZero (sig.subTApp (v0Ty `Peanis.Sub) sig.termZeroTy) sig.termZeroTy (sig.subSemTy s)
  subSucc := fun s t => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst2 henv `Peanis.Sub `Peanis.Term `Peanis.Term (subT v1 (app1 `Peanis.Term.succ v0)) (app1 `Peanis.Term.succ (subT v1 v0)) (subSem s) (termSem t) sig.termTy hs.subSucc (sig.subTApp (v1Ty `Peanis.Sub `Peanis.Term) (sig.termSuccApp (v0Ty `Peanis.Term))) (sig.termSuccApp (sig.subTApp (v1Ty `Peanis.Sub `Peanis.Term) (v0Ty `Peanis.Term))) (sig.subSemTy s) (sig.termSemTy t)
  subAdd := fun s t u => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst3 henv `Peanis.Sub `Peanis.Term `Peanis.Term `Peanis.Term (subT v2 (app2 `Peanis.Term.add v1 v0)) (app2 `Peanis.Term.add (subT v2 v1) (subT v2 v0)) (subSem s) (termSem t) (termSem u) sig.termTy sig.termTy sig.termTy hs.subAdd (sig.subTApp (v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (sig.termAddApp (v1Ty `Peanis.Term `Peanis.Term) (v0Ty `Peanis.Term))) (sig.termAddApp (sig.subTApp (v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (v1Ty `Peanis.Term `Peanis.Term)) (sig.subTApp (v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (v0Ty `Peanis.Term))) (sig.subSemTy s) (sig.termSemTy t) (sig.termSemTy u)
  subMul := fun s t u => by
    simpa [fn1,fn2,fn3,arr,c,v0,v1,v2,N,T,S,app1,app2,baseSub,pushT,idN,numAt,numFn,subT,upT,SubModel.liftN,SubModel.liftS,VExpr.inst,VExpr.instVar,natSem,natSem_lift,natSem_inst,PermitsAuthority.termSem_lift,PermitsAuthority.termSem_inst,subSem_lift,subSem_inst] using inst3 henv `Peanis.Sub `Peanis.Term `Peanis.Term `Peanis.Term (subT v2 (app2 `Peanis.Term.mul v1 v0)) (app2 `Peanis.Term.mul (subT v2 v1) (subT v2 v0)) (subSem s) (termSem t) (termSem u) sig.termTy sig.termTy sig.termTy hs.subMul (sig.subTApp (v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (sig.termMulApp (v1Ty `Peanis.Term `Peanis.Term) (v0Ty `Peanis.Term))) (sig.termMulApp (sig.subTApp (v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (v1Ty `Peanis.Term `Peanis.Term)) (sig.subTApp (v2Ty `Peanis.Sub `Peanis.Term `Peanis.Term) (v0Ty `Peanis.Term))) (sig.subSemTy s) (sig.termSemTy t) (sig.termSemTy u)
#print axioms closedRules
#print axioms instances
end SubAuthority
