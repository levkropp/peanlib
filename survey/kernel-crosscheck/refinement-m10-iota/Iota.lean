import Conversion10
import PeanisRules
namespace TypedIota
open Lean4Lean RestrictedDependent CompactDependent TypedConversion
structure Rule where
  uvars : Nat
  type : RExpr
  lhs : RExpr
  rhs : RExpr

def ruleEquation (r : Rule) : VDefEq :=
  ⟨r.uvars,erase r.lhs,erase r.rhs,erase r.type⟩

/-- Rules are a closed baseline input, not derived from arbitrary new definitions.
Main typing accepts arbitrary rules only conditionally on their separately stock-
validated exact equation identity and dependency closure. -/
def withRules (C : CheckEnv) (rs : List Rule) : VEnv where
  constants := (semantics C).constants
  defeqs q := (semantics C).defeqs q ∨ ∃ r ∈ rs, q = ruleEquation r

theorem includeRules (C : CheckEnv) (rs : List Rule) : semantics C ≤ withRules C rs := by
  constructor
  · intro n t h; exact h
  · intro d h; exact Or.inl h

abbrev EqR (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (l r t : RExpr) :=
  (withRules C rs).IsDefEq u (g.map erase) (erase l) (erase r) (erase t)

structure AppliedRule (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr) where
  lhs : RExpr
  rhs : RExpr
  type : RExpr
  proof : EqR C rs u g lhs rhs type

/-- Exact universe instantiation of an authenticated baseline equation. -/
def instantiateRule (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (r : Rule) (hr : r ∈ rs) (ls : List VLevel) :
    Option (AppliedRule C rs u g) :=
  if hl : ls.length = r.uvars then
    if hw : levelsWF u ls = true then
      some ⟨instL ls r.lhs,instL ls r.rhs,instL ls r.type,by
        have hdf : (withRules C rs).defeqs (ruleEquation r) := Or.inr ⟨r,hr,rfl⟩
        have h := VEnv.IsDefEq.extra (Γ:=g.map erase) hdf (levelsWF_sound hw) hl
        simpa [EqR,ruleEquation,erase_instL] using h⟩
    else none
  else none

def checkedC (C : CheckEnv) (u : Nat) (g : List RExpr) (e t : RExpr) :
    Option (PLift (Typing C u g e t)) := do
  let r ← inferC C u g 1024 e
  convertArgument C u g 1024 e t r

/-- Beta witnesses for an application can contract both rule sides. All
  body typing and argument dependencies are established before substitution. -/
def specializeBeta (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (q : AppliedRule C rs u g) (a : RExpr) :
    Option (AppliedRule C rs u g) :=
  match ht : q.type, hl : q.lhs, hr : q.rhs with
  | .pi A B,.lam A₁ l,.lam A₂ r => do
    if h₁ : A₁ = A then
      if h₂ : A₂ = A then
        let pa ← checkedC C u g a A
        let pl ← checkedC C u (A::g) l B
        let pr ← checkedC C u (A::g) r B
        have hlb := (beta_eq pl.down pa.down).mono (includeRules C rs)
        have hrb := (beta_eq pr.down pa.down).mono (includeRules C rs)
        have hp : EqR C rs u g (.lam A l) (.lam A r) (.pi A B) := by
          simpa [hl,hr,ht,h₁,h₂] using q.proof
        have happ : EqR C rs u g (.app (.lam A l) a) (.app (.lam A r) a) (inst a B 0) := by
          simp only [EqR,erase,erase_inst]
          exact .appDF hp (pa.down.mono (includeRules C rs))
        return ⟨inst a l 0, inst a r 0, inst a B 0,.trans (.symm hlb) (.trans happ hrb)⟩
      else none
    else none
  | _,_,_ => none
/-- Apply a baseline equality to a typed argument. When both sides are lambdas,
try typed beta contraction, not unchecked textual substitution. -/
def specializeOne (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (q : AppliedRule C rs u g) (a : RExpr) :
    Option (AppliedRule C rs u g) :=
  match hq : q.type with
  | .pi A B => do
    let ha ← inferC C u g 1024 a
    let pa ← convertArgument C u g 1024 a A ha
    have pp : EqR C rs u g (.app q.lhs a) (.app q.rhs a) (inst a B 0) := by
      simp only [EqR,erase,erase_inst]
      have hf := q.proof
      simp only [EqR] at hf
      have ht : erase q.type = .forallE (erase A) (erase B) := by simp [hq,erase]
      rw [ht] at hf
      exact .appDF hf (pa.down.mono (includeRules C rs))
    return ⟨.app q.lhs a,.app q.rhs a,inst a B 0,pp⟩
  | _ => none
def specializeAll (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr) :
    AppliedRule C rs u g → List RExpr → Option (AppliedRule C rs u g)
  | q,[] => some q
  | q,a::as => do
    let q₁ ← specializeBeta C rs u g q a
    specializeAll C rs u g q₁ as

/-- Optional conversion of the specialized result type (e.g. reduce the
  instantiated recursor motive). No untyped postprocessing. -/
def convertRuleType (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (q : AppliedRule C rs u g) (t : RExpr) :
    Option (AppliedRule C rs u g) := do
  let .sort l ← inferR C.sig u g q.type | none
  let h ← conv C u g 1024 q.type t (.sort l)
  return ⟨q.lhs,q.rhs,t,.defeqDF (h.down.mono (includeRules C rs)) q.proof⟩

def reduceRhs (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (q : AppliedRule C rs u g) : Option (AppliedRule C rs u g) := do
  let p ← headStep C u g q.rhs q.type
  return ⟨q.lhs,p.next,q.type,.trans q.proof (p.proof.mono (includeRules C rs))⟩

/-- Only compact Nat constructors collapse. Semantic erasure is unchanged. -/
def compact : RExpr → RExpr
  | .const n us => if n = ``Nat.zero ∧ us = [] then .nat 0 else .const n us
  | .app f a =>
    let f' := compact f
    let a' := compact a
    match f',a' with
    | .const n us,.nat k =>
      if n = ``Nat.succ ∧ us = [] then .nat (k+1) else .app f' a'
    | _,_ => .app f' a'
  | .lam a b => .lam (compact a) (compact b)
  | .pi a b => .pi (compact a) (compact b)
  | e => e

theorem compact_erase (e : RExpr) : erase (compact e) = erase e := by
  induction e with
  | const n us =>
    simp only [compact]
    split
    · rename_i h; obtain ⟨rfl,rfl⟩ := h; rfl
    · rfl
  | app f a ihf iha =>
    simp only [compact]
    split
    · rename_i n ls k hf ha
      split
      · rename_i h; obtain ⟨rfl,rfl⟩ := h
        simp only [erase]
        rw [← ihf,← iha,hf,ha]
        rfl
      · simp only [erase,ihf,iha]
    · rename_i f' a' h
      simp only [erase,ihf,iha]
  | lam a b ha hb => simp [compact,erase,ha,hb]
  | pi a b ha hb => simp [compact,erase,ha,hb]
  | bvar i => rfl
  | sort u => rfl
  | nat n => rfl

structure ExactStep (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (candidate t : RExpr) where
  next : RExpr
  proof : EqR C rs u g candidate next t

/-- A rule instance can only be used against the exact candidate and type
  checked by the previous steps. No trusting a constructor-name match alone. -/
def useExact (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (q : AppliedRule C rs u g) (candidate t : RExpr) :
    Option (ExactStep C rs u g candidate t) :=
  if h₁ : compact q.lhs = compact candidate then
    if h₂ : q.type = t then
      some ⟨compact q.rhs,by
        have eh := congrArg erase h₁
        rw [compact_erase,compact_erase] at eh
        simp only [EqR,compact_erase]
        rw [← eh,← h₂]
        exact q.proof⟩
    else none
  else none

/-- Untrusted first-order matcher. Its guesses are validated by specializeAll
  and useExact before any equality is introduced. It never needs trusted
  completeness. Binders in the residual pattern decline. -/
def matchPattern : RExpr → RExpr → List (Option RExpr) → Option (List (Option RExpr))
  | .bvar i,e,slots => do
    let old ← slots[i]?
    match old with
    | none => some (slots.set i (some e))
    | some t => if t == e then some slots else none
  | .app (.const n us) a,.nat (k+1),slots => do
    if n == ``Nat.succ && us == [] then matchPattern a (.nat k) slots else none
  | .const n us,.nat 0,slots =>
    if n == ``Nat.zero && us == [] then some slots else none
  | .app f a,.app f' a',slots => do
    let s ← matchPattern f f' slots
    matchPattern a a' s
  | .const n ls,.const n' ls',slots =>
    if n == n' && ls == ls' then some slots else none
  | .sort l,.sort l',slots => if l == l' then some slots else none
  | .nat n,.nat n',slots => if n == n' then some slots else none
  | _,_,_ => none

def stripRule : RExpr → Nat × RExpr
  | .lam _ b => let (n,t) := stripRule b; (n+1,t)
  | t => (0,t)

/-- Actual executable reduction: extract arguments by pattern matching,
  specialize the validated equation, normalize its type by a checked
  conversion, and require exact candidate equality. -/
def matchRule (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (r : Rule) (hr : r ∈ rs) (ls : List VLevel)
    (candidate t : RExpr) : Option (ExactStep C rs u g candidate t) := do
  let q ← instantiateRule C rs u g r hr ls
  let (n,pat) := stripRule q.lhs
  let slots ← matchPattern pat candidate (List.replicate n none)
  let args ← slots.reverse.mapM id
  let q ← specializeAll C rs u g q args
  let q ← if q.type == t then some q else convertRuleType C rs u g q t
  let q := (reduceRhs C rs u g q).getD q
  useExact C rs u g q candidate t

def headLevels : RExpr → List VLevel
  | .app f _ => headLevels f
  | .const _ ls => ls
  | _ => []

def tryRules (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (e t : RExpr) : Option (ExactStep C rs u g e t) :=
  rs.attach.findSome? fun ⟨r,hr⟩ =>
    matchRule C rs u g r hr (if r.uvars == 0 then [] else headLevels e) e t

def adjustType (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (e e' s t : RExpr) (p : EqR C rs u g e e' s) :
    Option (ExactStep C rs u g e t) :=
  if h : s = t then some ⟨e',h ▸ p⟩
  else do
    let .sort l ← inferR C.sig u g s | none
    let eq ← conv C u g 1024 s t (.sort l)
    some ⟨e',.defeqDF (eq.down.mono (includeRules C rs)) p⟩

def dependentBeta (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr)
    (f a t : RExpr) : Option (ExactStep C rs u g (.app f a) t) :=
  match hf : f with
  | .lam A b => do
    let pb ← inferC C u (A::g) 1024 b
    let pa ← checkedC C u g a A
    have p : EqR C rs u g (.app (.lam A b) a) (inst a b 0) (inst a pb.type 0) := (beta_eq pb.proof pa.down).mono (includeRules C rs)
    adjustType C rs u g (.app (.lam A b) a) (inst a b 0) (inst a pb.type 0) t p
  | _ => none

def headName : RExpr → Option Name
  | .app f _ => headName f
  | .const n _ => some n
  | _ => none

def preferArgs (e : RExpr) : Bool :=
  match headName e with
  | some n => n == ``Bool.and || n == ``Bool.or ||
    n == ``Peanis.Form.scoped || n == ``Peanis.Term.scoped ||
    n == ``Peanis.Form.firstOrder || n == ``Peanis.Theory.permits ||
    n == ``Peanis.ReplayBlock.take || n == ``Peanis.ReplayBlock.Block.passed || n == ``Peanis.ReplayBlock.Block.rest ||
    n == ``Peanis.ReplayBlock.State.ctx || n == ``Peanis.ReplayBlock.State.cert
  | none => false

/-- Bounded one-step reduction including generic baseline iota and dependent
  application congruence. A candidate without a typed step is not reduced. -/
def reduceOne (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr) :
    Nat → (e t : RExpr) → Option (ExactStep C rs u g e t)
  | 0,_,_ => none
  | fuel+1,e,t =>
    match tryRules C rs u g e t with
    | some p => some p
    | none =>
      let early : Option (ExactStep C rs u g e t) :=
        if preferArgs e then
          match e with
          | .app f a => do
            let hf ← inferC C u g 1024 f
            let pf ← forcePi C u g 1024 f hf
            let fromArg : Option (ExactStep C rs u g (.app f a) t) := do
              let q ← reduceOne C rs u g fuel a pf.domain
              have h : EqR C rs u g (.app f a) (.app f q.next) (inst a pf.body 0) := by
                simp only [EqR,erase,erase_inst]
                exact .appDF (pf.proof.mono (includeRules C rs)) q.proof
              adjustType C rs u g (.app f a) (.app f q.next) (inst a pf.body 0) t h
            match fromArg with
            | some p => some p
            | none =>
              if headName (.app f a) == some ``Peanis.ReplayBlock.take then do
                let pa ← checkedC C u g a pf.domain
                let q ← reduceOne C rs u g fuel f (.pi pf.domain pf.body)
                have h : EqR C rs u g (.app f a) (.app q.next a) (inst a pf.body 0) := by
                  simp only [EqR,erase,erase_inst]
                  exact .appDF q.proof (pa.down.mono (includeRules C rs))
                adjustType C rs u g (.app f a) (.app q.next a) (inst a pf.body 0) t h
              else none
          | _ => none
        else none
      match early with
      | some p => some p
      | none =>
        match headStep C u g e t with
        | some p => some ⟨p.next,p.proof.mono (includeRules C rs)⟩
        | none =>
          match e with
          | .app f a =>
            match dependentBeta C rs u g f a t with
            | some p => some p
            | none => do
                let hf ← inferC C u g 1024 f
                let pf ← forcePi C u g 1024 f hf
                let pa ← checkedC C u g a pf.domain
                match reduceOne C rs u g fuel f (.pi pf.domain pf.body) with
                | some q =>
                  have h : EqR C rs u g (.app f a) (.app q.next a) (inst a pf.body 0) := by
                    simp only [EqR,erase,erase_inst]
                    exact .appDF q.proof (pa.down.mono (includeRules C rs))
                  adjustType C rs u g (.app f a) (.app q.next a) (inst a pf.body 0) t h
                | none =>
                  let q ← reduceOne C rs u g fuel a pf.domain
                  have h : EqR C rs u g (.app f a) (.app f q.next) (inst a pf.body 0) := by
                    simp only [EqR,erase,erase_inst]
                    exact .appDF (pf.proof.mono (includeRules C rs)) q.proof
                  adjustType C rs u g (.app f a) (.app f q.next) (inst a pf.body 0) t h
          | _ => none

/-- Fuel-limited multi-step normalization returning a proof of the exact
  initial expression equal to the residual. Fuel/unsupported nodes can stop,
  but only the proved residual may be used in a later exact equality check. -/
def normalize (C : CheckEnv) (rs : List Rule) (u : Nat) (g : List RExpr) :
    Nat → (e t : RExpr) → Option (ExactStep C rs u g e t)
  | 0,e,t => do
    let p ← checkedC C u g e t
    some ⟨e,p.down.mono (includeRules C rs)⟩
  | fuel+1,e,t =>
    match reduceOne C rs u g 1024 e t with
    | some p =>
      match normalize C rs u g fuel p.next t with
      | some q => some ⟨q.next,.trans p.proof q.proof⟩
      | none => some p
    | none => do
      let q ← checkedC C u g e t
      some ⟨e,q.down.mono (includeRules C rs)⟩

#print axioms normalize
#print axioms reduceOne
#print axioms matchRule
#print axioms reduceRhs
#print axioms useExact
#print axioms convertRuleType#print axioms instantiateRule
#print axioms specializeBeta
#print axioms specializeAll
end TypedIota