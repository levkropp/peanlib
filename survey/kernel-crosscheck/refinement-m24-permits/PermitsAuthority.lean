import PermitsModel
open Lean4Lean CompactDependent PermitsModel
namespace PermitsAuthority
variable {env : VEnv} {U : Nat} {G : List VExpr}
def type0 : VExpr := .sort (.succ .zero)
structure Sig (env : VEnv) where
  nat : env.constants `Nat = some ⟨0,type0⟩
  term : env.constants `Peanis.Term = some ⟨0,type0⟩
  form : env.constants `Peanis.Form = some ⟨0,type0⟩
  theory : env.constants `Peanis.Theory = some ⟨0,type0⟩
  bool : env.constants `Bool = some ⟨0,type0⟩
  natZero : env.constants `Nat.zero = some ⟨0,N⟩
  natSucc : env.constants `Nat.succ = some ⟨0,(arr N N)⟩
  termVar : env.constants `Peanis.Term.var = some ⟨0,(arr N T)⟩
  termZero : env.constants `Peanis.Term.zero = some ⟨0,T⟩
  termSucc : env.constants `Peanis.Term.succ = some ⟨0,(arr T T)⟩
  termAdd : env.constants `Peanis.Term.add = some ⟨0,(arr T (arr T T))⟩
  termMul : env.constants `Peanis.Term.mul = some ⟨0,(arr T (arr T T))⟩
  formBot : env.constants `Peanis.Form.bot = some ⟨0,F⟩
  formEq : env.constants `Peanis.Form.eq = some ⟨0,(arr T (arr T F))⟩
  formMem : env.constants `Peanis.Form.mem = some ⟨0,(arr T (arr N F))⟩
  formImp : env.constants `Peanis.Form.imp = some ⟨0,(arr F (arr F F))⟩
  formAllN : env.constants `Peanis.Form.allN = some ⟨0,(arr F F)⟩
  formAllS : env.constants `Peanis.Form.allS = some ⟨0,(arr F F)⟩
  pa : env.constants `Peanis.Theory.pa = some ⟨0,Th⟩
  tt : env.constants `Bool.true = some ⟨0,B⟩
  ff : env.constants `Bool.false = some ⟨0,B⟩
  and : env.constants `Bool.and = some ⟨0,(arr B (arr B B))⟩
  firstOrder : env.constants `Peanis.Form.firstOrder = some ⟨0,(arr F B)⟩
  permits : env.constants `Peanis.Theory.permits = some ⟨0,(arr Th (arr F B))⟩
theorem tc (n : Name) (T : VExpr) (h : env.constants n = some ⟨0,T⟩) (hT : T.instL []=T) :
    env.HasType U G (c n) T := by
  rw [← hT]
  exact .constDF h (by simp) (by simp) rfl List.Forall₂.nil
theorem v0Ty (n : Name) : env.HasType U (c n::G) v0 (c n) := .bvar .zero
theorem v1Ty (a d : Name) : env.HasType U (c d::c a::G) v1 (c a) := .bvar (.succ .zero)
theorem Sig.natTy (sig : Sig env) : env.HasType U G (c `Nat) type0 := tc _ _ sig.nat rfl
theorem Sig.termTy (sig : Sig env) : env.HasType U G (c `Peanis.Term) type0 := tc _ _ sig.term rfl
theorem Sig.formTy (sig : Sig env) : env.HasType U G (c `Peanis.Form) type0 := tc _ _ sig.form rfl
theorem Sig.theoryTy (sig : Sig env) : env.HasType U G (c `Peanis.Theory) type0 := tc _ _ sig.theory rfl
theorem Sig.boolTy (sig : Sig env) : env.HasType U G (c `Bool) type0 := tc _ _ sig.bool rfl
theorem Sig.natZeroTy (sig : Sig env) : env.HasType U G (c `Nat.zero) N := tc _ _ sig.natZero rfl
theorem Sig.natSuccTy (sig : Sig env) : env.HasType U G (c `Nat.succ) (arr N N) := tc _ _ sig.natSucc rfl
theorem Sig.termVarTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.var) (arr N T) := tc _ _ sig.termVar rfl
theorem Sig.termZeroTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.zero) T := tc _ _ sig.termZero rfl
theorem Sig.termSuccTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.succ) (arr T T) := tc _ _ sig.termSucc rfl
theorem Sig.termAddTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.add) (arr T (arr T T)) := tc _ _ sig.termAdd rfl
theorem Sig.termMulTy (sig : Sig env) : env.HasType U G (c `Peanis.Term.mul) (arr T (arr T T)) := tc _ _ sig.termMul rfl
theorem Sig.formBotTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.bot) F := tc _ _ sig.formBot rfl
theorem Sig.formEqTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.eq) (arr T (arr T F)) := tc _ _ sig.formEq rfl
theorem Sig.formMemTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.mem) (arr T (arr N F)) := tc _ _ sig.formMem rfl
theorem Sig.formImpTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.imp) (arr F (arr F F)) := tc _ _ sig.formImp rfl
theorem Sig.formAllNTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.allN) (arr F F) := tc _ _ sig.formAllN rfl
theorem Sig.formAllSTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.allS) (arr F F) := tc _ _ sig.formAllS rfl
theorem Sig.paTy (sig : Sig env) : env.HasType U G (c `Peanis.Theory.pa) Th := tc _ _ sig.pa rfl
theorem Sig.ttTy (sig : Sig env) : env.HasType U G (c `Bool.true) B := tc _ _ sig.tt rfl
theorem Sig.ffTy (sig : Sig env) : env.HasType U G (c `Bool.false) B := tc _ _ sig.ff rfl
theorem Sig.andTy (sig : Sig env) : env.HasType U G (c `Bool.and) (arr B (arr B B)) := tc _ _ sig.and rfl
theorem Sig.firstOrderTy (sig : Sig env) : env.HasType U G (c `Peanis.Form.firstOrder) (arr F B) := tc _ _ sig.firstOrder rfl
theorem Sig.permitsTy (sig : Sig env) : env.HasType U G (c `Peanis.Theory.permits) (arr Th (arr F B)) := tc _ _ sig.permits rfl
theorem Sig.natSuccApp (sig : Sig env) (ha : env.HasType U G a N) : env.HasType U G (app1 `Nat.succ a) N := .appDF sig.natSuccTy ha
theorem Sig.termVarApp (sig : Sig env) (ha : env.HasType U G a N) : env.HasType U G (app1 `Peanis.Term.var a) T := .appDF sig.termVarTy ha
theorem Sig.termSuccApp (sig : Sig env) (ha : env.HasType U G a T) : env.HasType U G (app1 `Peanis.Term.succ a) T := .appDF sig.termSuccTy ha
theorem Sig.formAllNApp (sig : Sig env) (ha : env.HasType U G a F) : env.HasType U G (app1 `Peanis.Form.allN a) F := .appDF sig.formAllNTy ha
theorem Sig.formAllSApp (sig : Sig env) (ha : env.HasType U G a F) : env.HasType U G (app1 `Peanis.Form.allS a) F := .appDF sig.formAllSTy ha
theorem Sig.firstOrderApp (sig : Sig env) (ha : env.HasType U G a F) : env.HasType U G (app1 `Peanis.Form.firstOrder a) B := .appDF sig.firstOrderTy ha
theorem Sig.termAddApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b T) : env.HasType U G (app2 `Peanis.Term.add a b) T := .appDF (.appDF sig.termAddTy ha) hb
theorem Sig.termMulApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b T) : env.HasType U G (app2 `Peanis.Term.mul a b) T := .appDF (.appDF sig.termMulTy ha) hb
theorem Sig.formEqApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b T) : env.HasType U G (app2 `Peanis.Form.eq a b) F := .appDF (.appDF sig.formEqTy ha) hb
theorem Sig.formMemApp (sig : Sig env) (ha : env.HasType U G a T) (hb : env.HasType U G b N) : env.HasType U G (app2 `Peanis.Form.mem a b) F := .appDF (.appDF sig.formMemTy ha) hb
theorem Sig.formImpApp (sig : Sig env) (ha : env.HasType U G a F) (hb : env.HasType U G b F) : env.HasType U G (app2 `Peanis.Form.imp a b) F := .appDF (.appDF sig.formImpTy ha) hb
theorem Sig.andApp (sig : Sig env) (ha : env.HasType U G a B) (hb : env.HasType U G b B) : env.HasType U G (app2 `Bool.and a b) B := .appDF (.appDF sig.andTy ha) hb
theorem Sig.permitsApp (sig : Sig env) (ha : env.HasType U G a Th) (hb : env.HasType U G b F) : env.HasType U G (app2 `Peanis.Theory.permits a b) B := .appDF (.appDF sig.permitsTy ha) hb

theorem Sig.numTy (sig : Sig env) (n : Nat) : env.HasType U G (natSem n) N := by
  induction n with
  | zero=>exact sig.natZeroTy
  | succ n ih=>exact sig.natSuccApp ih
theorem Sig.termSemTy (sig : Sig env) (t : Term) : env.HasType U G (termSem t) T := by
  induction t with
  | zero=>exact sig.termZeroTy
  | var n=>exact sig.termVarApp (sig.numTy n)
  | succ _ ih=>exact sig.termSuccApp ih
  | add _ _ ih1 ih2=>exact sig.termAddApp ih1 ih2
  | mul _ _ ih1 ih2=>exact sig.termMulApp ih1 ih2
theorem Sig.formSemTy (sig : Sig env) (f : Form) : env.HasType U G (formSem f) F := by
  induction f with
  | bot=>exact sig.formBotTy
  | eq a b=>exact sig.formEqApp (sig.termSemTy a) (sig.termSemTy b)
  | mem a i=>exact sig.formMemApp (sig.termSemTy a) (sig.numTy i)
  | imp _ _ ih1 ih2=>exact sig.formImpApp ih1 ih2
  | allN _ ih=>exact sig.formAllNApp ih
  | allS _ ih=>exact sig.formAllSApp ih
theorem Sig.boolSemTy (sig : Sig env) (b : Bool) : env.HasType U G (boolSem b) B := by
  cases b
  · exact sig.ffTy
  · exact sig.ttTy
@[simp] theorem termSem_lift (t : Term) (n k:Nat) :
    (termSem t).liftN n k=termSem t := by
  induction t <;> simp [termSem,app1,app2,c,VExpr.liftN, *]
@[simp] theorem termSem_inst (t : Term) (a : VExpr) (k:Nat) :
    (termSem t).inst a k=termSem t := by
  induction t <;> simp [termSem,app1,app2,c,VExpr.inst, *]
@[simp] theorem formSem_lift (f : Form) (n k:Nat) :
    (formSem f).liftN n k=formSem f := by
  induction f <;> simp [formSem,app1,app2,c,VExpr.liftN, *]
@[simp] theorem formSem_inst (f : Form) (a : VExpr) (k:Nat) :
    (formSem f).inst a k=formSem f := by
  induction f <;> simp [formSem,app1,app2,c,VExpr.inst, *]
@[simp] theorem boolSem_lift (b:Bool)(n k:Nat) : (boolSem b).liftN n k=boolSem b := by cases b <;> rfl
@[simp] theorem boolSem_inst (b:Bool)(a:VExpr)(k:Nat) : (boolSem b).inst a k=boolSem b := by cases b <;> rfl
structure ClosedRules (env : VEnv) (U : Nat) (G : List VExpr) where
  firstBot : env.IsDefEq U G (app1 `Peanis.Form.firstOrder (c `Peanis.Form.bot)) (c `Bool.true) B
  firstEq : env.IsDefEq U G (fn2 T T (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.eq v1 v0))) (fn2 T T (c `Bool.true)) (arr T (arr T B))
  firstMem : env.IsDefEq U G (fn2 T N (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.mem v1 v0))) (fn2 T N (c `Bool.false)) (arr T (arr N B))
  firstImp : env.IsDefEq U G (fn2 F F (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.imp v1 v0))) (fn2 F F (app2 `Bool.and (app1 `Peanis.Form.firstOrder v1) (app1 `Peanis.Form.firstOrder v0))) (arr F (arr F B))
  firstAllN : env.IsDefEq U G (fn1 F (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allN v0))) (fn1 F (app1 `Peanis.Form.firstOrder v0)) (arr F B)
  firstAllS : env.IsDefEq U G (fn1 F (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allS v0))) (fn1 F (c `Bool.false)) (arr F B)
  permitsPA : env.IsDefEq U G (fn1 F (app2 `Peanis.Theory.permits (c `Peanis.Theory.pa) v0)) (fn1 F (app1 `Peanis.Form.firstOrder v0)) (arr F B)
  andFalse : env.IsDefEq U G (fn1 B (app2 `Bool.and (c `Bool.false) v0)) (fn1 B (c `Bool.false)) (arr B B)
  andTrue : env.IsDefEq U G (fn1 B (app2 `Bool.and (c `Bool.true) v0)) (fn1 B v0) (arr B B)
def mkRule (l r t:VExpr) : VDefEq := ⟨0,l,r,t⟩
def finiteRules : List (Name×VDefEq) := [
  (`CheckerRules.firstBot,mkRule (app1 `Peanis.Form.firstOrder (c `Peanis.Form.bot)) (c `Bool.true) B),
  (`CheckerRules.firstEq,mkRule (fn2 T T (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.eq v1 v0))) (fn2 T T (c `Bool.true)) (arr T (arr T B))),
  (`CheckerRules.firstMem,mkRule (fn2 T N (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.mem v1 v0))) (fn2 T N (c `Bool.false)) (arr T (arr N B))),
  (`CheckerRules.firstImp,mkRule (fn2 F F (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.imp v1 v0))) (fn2 F F (app2 `Bool.and (app1 `Peanis.Form.firstOrder v1) (app1 `Peanis.Form.firstOrder v0))) (arr F (arr F B))),
  (`CheckerRules.firstAllN,mkRule (fn1 F (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allN v0))) (fn1 F (app1 `Peanis.Form.firstOrder v0)) (arr F B)),
  (`CheckerRules.firstAllS,mkRule (fn1 F (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allS v0))) (fn1 F (c `Bool.false)) (arr F B)),
  (`CheckerRules.permitsPA,mkRule (fn1 F (app2 `Peanis.Theory.permits (c `Peanis.Theory.pa) v0)) (fn1 F (app1 `Peanis.Form.firstOrder v0)) (arr F B)),
  (`StockRules.boolAndFalse,mkRule (fn1 B (app2 `Bool.and (c `Bool.false) v0)) (fn1 B (c `Bool.false)) (arr B B)),
  (`StockRules.boolAndTrue,mkRule (fn1 B (app2 `Bool.and (c `Bool.true) v0)) (fn1 B v0) (arr B B))
]
theorem closedRules (h : ∀ r ∈ finiteRules, env.defeqs r.2) : ClosedRules env U G where
  firstBot := by
    have hr := h (`CheckerRules.firstBot,mkRule (app1 `Peanis.Form.firstOrder (c `Peanis.Form.bot)) (c `Bool.true) B) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  firstEq := by
    have hr := h (`CheckerRules.firstEq,mkRule (fn2 T T (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.eq v1 v0))) (fn2 T T (c `Bool.true)) (arr T (arr T B))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  firstMem := by
    have hr := h (`CheckerRules.firstMem,mkRule (fn2 T N (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.mem v1 v0))) (fn2 T N (c `Bool.false)) (arr T (arr N B))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  firstImp := by
    have hr := h (`CheckerRules.firstImp,mkRule (fn2 F F (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.imp v1 v0))) (fn2 F F (app2 `Bool.and (app1 `Peanis.Form.firstOrder v1) (app1 `Peanis.Form.firstOrder v0))) (arr F (arr F B))) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  firstAllN := by
    have hr := h (`CheckerRules.firstAllN,mkRule (fn1 F (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allN v0))) (fn1 F (app1 `Peanis.Form.firstOrder v0)) (arr F B)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  firstAllS := by
    have hr := h (`CheckerRules.firstAllS,mkRule (fn1 F (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allS v0))) (fn1 F (c `Bool.false)) (arr F B)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  permitsPA := by
    have hr := h (`CheckerRules.permitsPA,mkRule (fn1 F (app2 `Peanis.Theory.permits (c `Peanis.Theory.pa) v0)) (fn1 F (app1 `Peanis.Form.firstOrder v0)) (arr F B)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  andFalse := by
    have hr := h (`StockRules.boolAndFalse,mkRule (fn1 B (app2 `Bool.and (c `Bool.false) v0)) (fn1 B (c `Bool.false)) (arr B B)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
  andTrue := by
    have hr := h (`StockRules.boolAndTrue,mkRule (fn1 B (app2 `Bool.and (c `Bool.true) v0)) (fn1 B v0) (arr B B)) (by simp [finiteRules])
    exact VEnv.IsDefEq.extra (ls:=[]) hr (by simp) rfl
structure Instances (env : VEnv) (U : Nat) (G : List VExpr) where
  firstBot : env.IsDefEq U G (app1 `Peanis.Form.firstOrder (c `Peanis.Form.bot)) (c `Bool.true) B
  firstEq : ∀ a b, env.IsDefEq U G (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.eq (termSem a) (termSem b))) (c `Bool.true) B
  firstMem : ∀ a i, env.IsDefEq U G (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.mem (termSem a) (natSem i))) (c `Bool.false) B
  firstImp : ∀ a b, env.IsDefEq U G (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.imp (formSem a) (formSem b))) (app2 `Bool.and (app1 `Peanis.Form.firstOrder (formSem a)) (app1 `Peanis.Form.firstOrder (formSem b))) B
  firstAllN : ∀ a, env.IsDefEq U G (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allN (formSem a))) (app1 `Peanis.Form.firstOrder (formSem a)) B
  firstAllS : ∀ a, env.IsDefEq U G (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allS (formSem a))) (c `Bool.false) B
  permitsPA : ∀ a, env.IsDefEq U G (app2 `Peanis.Theory.permits (c `Peanis.Theory.pa) (formSem a)) (app1 `Peanis.Form.firstOrder (formSem a)) B
  andFalse : ∀ a, env.IsDefEq U G (app2 `Bool.and (c `Bool.false) (boolSem a)) (c `Bool.false) B
  andTrue : ∀ a, env.IsDefEq U G (app2 `Bool.and (c `Bool.true) (boolSem a)) (boolSem a) B
theorem instances (henv : env.Ordered) (sig : Sig env) (hs : ClosedRules env U G) : Instances env U G where
  firstBot := hs.firstBot
  firstEq := fun a b => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst2 henv `Peanis.Term `Peanis.Term `Bool (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.eq v1 v0)) (c `Bool.true) (termSem a) (termSem b) sig.termTy hs.firstEq (sig.firstOrderApp (sig.formEqApp (v1Ty `Peanis.Term `Peanis.Term) (v0Ty `Peanis.Term))) sig.ttTy (sig.termSemTy a) (sig.termSemTy b)
  firstMem := fun a i => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst2 henv `Peanis.Term `Nat `Bool (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.mem v1 v0)) (c `Bool.false) (termSem a) (natSem i) sig.natTy hs.firstMem (sig.firstOrderApp (sig.formMemApp (v1Ty `Peanis.Term `Nat) (v0Ty `Nat))) sig.ffTy (sig.termSemTy a) (sig.numTy i)
  firstImp := fun a b => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst2 henv `Peanis.Form `Peanis.Form `Bool (app1 `Peanis.Form.firstOrder (app2 `Peanis.Form.imp v1 v0)) (app2 `Bool.and (app1 `Peanis.Form.firstOrder v1) (app1 `Peanis.Form.firstOrder v0)) (formSem a) (formSem b) sig.formTy hs.firstImp (sig.firstOrderApp (sig.formImpApp (v1Ty `Peanis.Form `Peanis.Form) (v0Ty `Peanis.Form))) (sig.andApp (sig.firstOrderApp (v1Ty `Peanis.Form `Peanis.Form)) (sig.firstOrderApp (v0Ty `Peanis.Form))) (sig.formSemTy a) (sig.formSemTy b)
  firstAllN := fun a => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst1 F B (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allN v0)) (app1 `Peanis.Form.firstOrder v0) (formSem a) hs.firstAllN (sig.firstOrderApp (sig.formAllNApp (v0Ty `Peanis.Form))) (sig.firstOrderApp (v0Ty `Peanis.Form)) (sig.formSemTy a)
  firstAllS := fun a => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst1 F B (app1 `Peanis.Form.firstOrder (app1 `Peanis.Form.allS v0)) (c `Bool.false) (formSem a) hs.firstAllS (sig.firstOrderApp (sig.formAllSApp (v0Ty `Peanis.Form))) sig.ffTy (sig.formSemTy a)
  permitsPA := fun a => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst1 F B (app2 `Peanis.Theory.permits (c `Peanis.Theory.pa) v0) (app1 `Peanis.Form.firstOrder v0) (formSem a) hs.permitsPA (sig.permitsApp sig.paTy (v0Ty `Peanis.Form)) (sig.firstOrderApp (v0Ty `Peanis.Form)) (sig.formSemTy a)
  andFalse := fun a => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst1 B B (app2 `Bool.and (c `Bool.false) v0) (c `Bool.false) (boolSem a) hs.andFalse (sig.andApp sig.ffTy (v0Ty `Bool)) sig.ffTy (sig.boolSemTy a)
  andTrue := fun a => by
    simpa [fn1,fn2,arr,c,v0,v1,N,T,F,B,Th,app1,app2,VExpr.inst,VExpr.instVar,termSem_lift,termSem_inst,formSem_lift,formSem_inst,boolSem_lift,boolSem_inst,natSem_lift,natSem_inst] using inst1 B B (app2 `Bool.and (c `Bool.true) v0) v0 (boolSem a) hs.andTrue (sig.andApp sig.ttTy (v0Ty `Bool)) (v0Ty `Bool) (sig.boolSemTy a)
#print axioms closedRules
#print axioms instances
end PermitsAuthority
