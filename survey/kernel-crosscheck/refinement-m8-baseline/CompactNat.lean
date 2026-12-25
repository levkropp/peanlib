import Dependent
namespace CompactDependent
open Lean4Lean RestrictedDependent

/-- Compact Nat literal trees in the executable checker; unary semantic expansion
appears only in erased proof statement, not in runtime inference. -/
inductive RExpr where
  | bvar (i : Nat)
  | sort (u : VLevel)
  | const (name : Name) (us : List VLevel)
  | app (f a : RExpr)
  | lam (a b : RExpr)
  | pi (a b : RExpr)
  | nat (n : Nat)
  deriving DecidableEq

def natSem : Nat → VExpr
  | 0 => .const ``Nat.zero []
  | n+1 => .app (.const ``Nat.succ []) (natSem n)

def erase : RExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (erase f) (erase a)
  | .lam a b => .lam (erase a) (erase b)
  | .pi a b => .forallE (erase a) (erase b)
  | .nat n => natSem n

def liftN (n : Nat) : RExpr → Nat → RExpr
  | .bvar i,k => .bvar (liftVar n i k)
  | .app f a,k => .app (liftN n f k) (liftN n a k)
  | .lam a b,k => .lam (liftN n a k) (liftN n b (k+1))
  | .pi a b,k => .pi (liftN n a k) (liftN n b (k+1))
  | e,_ => e

def inst (a : RExpr) : RExpr → Nat → RExpr
  | .bvar i,k => if i < k then .bvar i else if i=k then liftN k a 0 else .bvar (i-1)
  | .app f x,k => .app (inst a f k) (inst a x k)
  | .lam A B,k => .lam (inst a A k) (inst a B (k+1))
  | .pi A B,k => .pi (inst a A k) (inst a B (k+1))
  | e,_ => e

def instL (ls : List VLevel) : RExpr → RExpr
  | .sort u => .sort (u.inst ls)
  | .const c us => .const c (us.map (VLevel.inst ls))
  | .app f a => .app (instL ls f) (instL ls a)
  | .lam A B => .lam (instL ls A) (instL ls B)
  | .pi A B => .pi (instL ls A) (instL ls B)
  | e => e

@[simp] theorem natSem_lift (n k i : Nat) : (natSem n).liftN k i = natSem n := by
  induction n <;> simp [natSem,VExpr.liftN, *]
@[simp] theorem natSem_inst (n k : Nat) (a : VExpr) : (natSem n).inst a k = natSem n := by
  induction n <;> simp [natSem,VExpr.inst, *]
@[simp] theorem natSem_instL (n : Nat) (ls : List VLevel) : (natSem n).instL ls = natSem n := by
  induction n <;> simp [natSem,VExpr.instL, *]

theorem erase_lift (e : RExpr) (n k : Nat) : erase (liftN n e k) = (erase e).liftN n k := by
  induction e generalizing k <;> simp [liftN,erase,VExpr.liftN, *]
theorem erase_inst (e a : RExpr) (k : Nat) : erase (inst a e k) = (erase e).inst (erase a) k := by
  induction e generalizing k <;> simp [inst,erase,VExpr.inst, *]
  case bvar i =>
    by_cases h : i < k
    · simp [VExpr.instVar,h,erase]
    · by_cases he : i = k <;> simp [VExpr.instVar,h,he,erase,erase_lift]
theorem erase_instL (e : RExpr) (ls : List VLevel) : erase (instL ls e) = (erase e).instL ls := by
  induction e <;> simp [instL,erase,VExpr.instL, *]

structure RConstant where
  uvars : Nat
  type : RExpr
  deriving DecidableEq
abbrev REnv := Name → Option RConstant
def eraseEnv (env : REnv) : VEnv where
  constants n := (env n).map fun c => ⟨c.uvars,erase c.type⟩
  defeqs _ := False

def lookupR : List RExpr → Nat → Option RExpr
  | [], _ => none
  | a::_,0 => some (liftN 1 a 0)
  | _::g,i+1 => (lookupR g i).map fun e => liftN 1 e 0

theorem lookupR_sound (h : lookupR g i = some a) :
    Lookup (g.map erase) i (erase a) := by
  induction g generalizing i a with
  | nil => simp [lookupR] at h
  | cons b g ih =>
    cases i with
    | zero =>
      simp [lookupR] at h; subst a
      simpa [erase_lift] using (Lookup.zero (ty:=erase b) (Γ:=g.map erase))
    | succ i =>
      cases ht : lookupR g i with
      | none => simp [lookupR,ht] at h
      | some t =>
        simp [lookupR,ht] at h
        subst a
        simpa [erase_lift] using (Lookup.succ (A:=erase b) (ih ht))

def natReady (env : REnv) : Bool :=
  decide (env ``Nat = some ⟨0,.sort (.succ .zero)⟩) &&
  decide (env ``Nat.zero = some ⟨0,.const ``Nat []⟩) &&
  decide (env ``Nat.succ = some ⟨0,.pi (.const ``Nat []) (.const ``Nat [])⟩)

theorem natSem_sound (h : natReady env = true) :
    (eraseEnv env).HasType u g (natSem n) (.const ``Nat []) := by
  simp [natReady] at h
  obtain ⟨⟨hn,hz⟩,hs⟩ := h
  have hz' : (eraseEnv env).constants ``Nat.zero = some ⟨0,.const ``Nat []⟩ := by simp [eraseEnv,hz,erase]
  have hs' : (eraseEnv env).constants ``Nat.succ = some ⟨0,.forallE (.const ``Nat []) (.const ``Nat [])⟩ := by simp [eraseEnv,hs,erase]
  have zeroTy : (eraseEnv env).HasType u g (.const ``Nat.zero []) (.const ``Nat []) := by
    exact .constDF hz' (by simp) (by simp) rfl .nil
  have succTy : (eraseEnv env).HasType u g (.const ``Nat.succ []) (.forallE (.const ``Nat []) (.const ``Nat [])) := by
    exact .constDF hs' (by simp) (by simp) rfl .nil
  induction n with
  | zero => exact zeroTy
  | succ n ih => exact .appDF succTy ih

def inferR (env : REnv) (u : Nat) (g : List RExpr) : RExpr → Option RExpr
  | .nat _ => if natReady env then some (.const ``Nat []) else none
  | .bvar i => lookupR g i
  | .sort l => if l.WF u then some (.sort (.succ l)) else none
  | .const c ls => do
    let ci ← env c
    if ls.length == ci.uvars && levelsWF u ls then some (instL ls ci.type) else none
  | .app f a => do
    let .pi A B ← inferR env u g f | none
    let t ← inferR env u g a
    if t = A then some (inst a B 0) else none
  | .lam A body => do
    let .sort _ ← inferR env u g A | none
    let B ← inferR env u (A::g) body
    some (.pi A B)
  | .pi A B => do
    let .sort l ← inferR env u g A | none
    let .sort m ← inferR env u (A::g) B | none
    some (.sort (.imax l m))

theorem inferR_sound (h : inferR env u g e = some t) :
    (eraseEnv env).HasType u (g.map erase) (erase e) (erase t) := by
  induction e generalizing g t with
  | nat n =>
    by_cases hn : natReady env = true
    · simp [inferR,hn] at h
      subst t
      exact natSem_sound hn
    · simp [inferR,hn] at h
  | bvar i => exact .bvar (lookupR_sound h)
  | sort l =>
    by_cases hl : l.WF u
    · simp [inferR,hl] at h; subst t; exact .sortDF hl hl rfl
    · simp [inferR,hl] at h
  | const c ls =>
    cases hc : env c with
    | none => simp [inferR,hc] at h
    | some ci =>
      by_cases hlen : ls.length = ci.uvars
      · by_cases hlevels : levelsWF u ls = true
        · simp [inferR,hc,hlen,hlevels] at h
          subst t
          have hc' : (eraseEnv env).constants c = some ⟨ci.uvars,erase ci.type⟩ := by simp [eraseEnv,hc]
          rw [erase_instL]
          exact .constDF hc' (levelsWF_sound hlevels) (levelsWF_sound hlevels) hlen (levelsReflexive ls)
        · simp [inferR,hc,hlen,hlevels] at h
      · simp [inferR,hc,hlen] at h
  | app f a ihf iha =>
    cases hf : inferR env u g f with
    | none => simp [inferR,hf] at h
    | some ft =>
      cases ft <;> simp [inferR,hf] at h
      case pi A B =>
        cases ha : inferR env u g a with
        | none => simp [ha] at h
        | some atype =>
          by_cases he : atype = A
          · simp [ha,he] at h; subst t
            rw [erase_inst]
            exact .appDF (ihf hf) (he ▸ iha ha)
          · simp [ha,he] at h
  | lam A body ihA ihb =>
    cases ha : inferR env u g A with
    | none => simp [inferR,ha] at h
    | some atype =>
      cases atype <;> simp [inferR,ha] at h
      case sort l =>
        cases hb : inferR env u (A::g) body with
        | none => simp [hb] at h
        | some B => simp [hb] at h; subst t; exact .lamDF (ihA ha) (ihb hb)
  | pi A B ihA ihB =>
    cases ha : inferR env u g A with
    | none => simp [inferR,ha] at h
    | some atype =>
      cases atype <;> simp [inferR,ha] at h
      case sort l =>
        cases hb : inferR env u (A::g) B with
        | none => simp [hb] at h
        | some btype =>
          cases btype <;> simp [hb] at h
          case sort m => subst t; exact .forallEDF (ihA ha) (ihB hb)

#print axioms natSem_sound
#print axioms erase_lift
#print axioms erase_inst
#print axioms erase_instL
#print axioms inferR_sound
end CompactDependent