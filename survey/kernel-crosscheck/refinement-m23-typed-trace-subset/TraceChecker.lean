import Conversion10
import BinderSource
open Lean4Lean CompactDependent
namespace SleanTrace

structure J where
  ctx : List RExpr
  lhs : RExpr
  rhs : RExpr
  ty : RExpr
  deriving DecidableEq

def Holds (env : VEnv) (U : Nat) (j : J) : Prop :=
  env.IsDefEq U (j.ctx.map erase) (erase j.lhs) (erase j.rhs) (erase j.ty)

structure Checked (env : VEnv) (U : Nat) where
  j : J
  proof : Holds env U j

def leaf (sig : REnv) (env : VEnv) (U : Nat) (incl : eraseEnv sig ≤ env)
    (g : List RExpr) (e : RExpr) : Option (Checked env U) :=
  match h : inferR sig U g e with
  | none => none
  | some t => some ⟨⟨g,e,e,t⟩,(inferR_sound h).mono incl⟩

def symm (p : Checked env U) : Checked env U :=
  match p with
  | ⟨⟨g,l,r,t⟩,hp⟩ => ⟨⟨g,r,l,t⟩,.symm hp⟩

def trans (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨g,l,r,t⟩,hp⟩,⟨⟨g',r',s,t'⟩,hq⟩ =>
    if h : g'=g ∧ r'=r ∧ t'=t then
      some ⟨⟨g,l,s,t⟩,by obtain ⟨rfl,rfl,rfl⟩ := h; exact .trans hp hq⟩
    else none

def app (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨g,f,f',.pi A B⟩,hp⟩,⟨⟨g',a,a',T⟩,hq⟩ =>
    if h : g'=g ∧ T=A then
      some ⟨⟨g,.app f a,.app f' a',inst a B 0⟩,by
        obtain ⟨rfl,rfl⟩:=h
        simp only [Holds,erase,erase_inst]
        exact .appDF hp hq⟩
    else none
  | _,_ => none

def castTy (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨g,A,B,.sort _⟩,hp⟩,⟨⟨g',a,b,T⟩,hq⟩ =>
    if h : g'=g ∧ T=A then
      some ⟨⟨g,a,b,B⟩,by obtain ⟨rfl,rfl⟩:=h; exact .defeqDF hp hq⟩
    else none
  | _,_ => none

def lamLeft (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨g,A,D,.sort _⟩,hp⟩,⟨⟨g',b,c,B⟩,hq⟩ =>
    if h : g'=A::g then
      some ⟨⟨g,.lam A b,.lam D c,.pi A B⟩,by
        subst g'; exact .lamDF hp hq⟩
    else none
  | _,_ => none

def lamRight (henv : env.Ordered) (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨g,A,D,.sort _⟩,hp⟩,⟨⟨g',b,c,B⟩,hq⟩ =>
    if h : g'=D::g then
      some ⟨⟨g,.lam A b,.lam D c,.pi A B⟩,by
        subst g'; exact SleanBinder.lamRight henv hp hq⟩
    else none
  | _,_ => none

def piLeft (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨g,A,D,.sort u⟩,hp⟩,⟨⟨g',b,c,.sort v⟩,hq⟩ =>
    if h : g'=A::g then
      some ⟨⟨g,.pi A b,.pi D c,.sort (.imax u v)⟩,by
        subst g'; exact .forallEDF hp hq⟩
    else none
  | _,_ => none

def piRight (henv : env.Ordered) (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨g,A,D,.sort u⟩,hp⟩,⟨⟨g',b,c,.sort v⟩,hq⟩ =>
    if h : g'=D::g then
      some ⟨⟨g,.pi A b,.pi D c,.sort (.imax u v)⟩,by
        subst g'; exact SleanBinder.piRight henv hp hq⟩
    else none
  | _,_ => none

def beta (p q : Checked env U) : Option (Checked env U) :=
  match p,q with
  | ⟨⟨A::g,b,c,B⟩,hp⟩,⟨⟨g',a,a',T⟩,hq⟩ =>
    if h : g'=g ∧ T=A ∧ c=b ∧ a'=a then
      some ⟨⟨g,.app (.lam A b) a, inst a b 0,inst a B 0⟩,by
        obtain ⟨rfl,rfl,rfl,rfl⟩:=h
        simp only [Holds,erase,erase_inst]
        exact .beta hp hq⟩
    else none
  | _,_ => none

def eta (p : Checked env U) : Option (Checked env U) :=
  match p with
  | ⟨⟨g,l,r,.pi A B⟩,hp⟩ =>
    if h : l=r then
      some ⟨⟨g,.lam A (.app (liftN 1 l 0) (.bvar 0)),l,.pi A B⟩,by
        subst r
        simp only [Holds,erase,erase_lift]
        exact .eta hp⟩
    else none
  | _ => none

def proofIrrel (p q r : Checked env U) : Option (Checked env U) :=
  match p,q,r with
  | ⟨⟨g,P,Q,.sort .zero⟩,hp⟩,⟨⟨g',a,a',P'⟩,hq⟩,⟨⟨g'',b,b',Q'⟩,hr⟩ =>
    if h : g'=g ∧ g''=g ∧ a'=a ∧ b'=b ∧ P'=P ∧ Q'=Q then
      some ⟨⟨g,a,b,P⟩,by
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩:=h
        have hP := VEnv.IsDefEq.hasType hp |>.1
        exact .proofIrrel hP hq (.defeqDF (.symm hp) hr)⟩
    else none
  | _,_,_ => none

/-- Checked explicit leaf authority lookup, never accept caller-provided
arbitrary definitional equation. The proof must come from fixed verified
environment table. -/
structure Authority (env : VEnv) (U : Nat) where
  rules : Array (Checked env U)

inductive Rule where
  | leaf (ctx : List RExpr) (e : RExpr)
  | authority (i : Nat)
  | symm (i : Nat)
  | trans (i j : Nat)
  | app (i j : Nat)
  | castTy (i j : Nat)
  | lamLeft (i j : Nat)
  | lamRight (i j : Nat)
  | piLeft (i j : Nat)
  | piRight (i j : Nat)
  | beta (i j : Nat)
  | eta (i : Nat)
  | proofIrrel (i j k : Nat)

structure Row where
  rule : Rule
  claim : J

def evalRule (sig : REnv) (env : VEnv) (U : Nat) (incl : eraseEnv sig ≤ env)
    (ord : env.Ordered) (auth : Authority env U) (previous : Array (Checked env U)) :
    Rule → Option (Checked env U)
  | .leaf g e => leaf sig env U incl g e
  | .authority i => auth.rules[i]?
  | .symm i => (previous[i]?).map symm
  | .trans i j => do trans (← previous[i]?) (← previous[j]?)
  | .app i j => do app (← previous[i]?) (← previous[j]?)
  | .castTy i j => do castTy (← previous[i]?) (← previous[j]?)
  | .lamLeft i j => do lamLeft (← previous[i]?) (← previous[j]?)
  | .lamRight i j => do lamRight ord (← previous[i]?) (← previous[j]?)
  | .piLeft i j => do piLeft (← previous[i]?) (← previous[j]?)
  | .piRight i j => do piRight ord (← previous[i]?) (← previous[j]?)
  | .beta i j => do beta (← previous[i]?) (← previous[j]?)
  | .eta i => do eta (← previous[i]?)
  | .proofIrrel i j k => do proofIrrel (← previous[i]?) (← previous[j]?) (← previous[k]?)

def checkRow (sig : REnv) (env : VEnv) (U : Nat) (incl : eraseEnv sig ≤ env)
    (ord : env.Ordered) (auth : Authority env U) (previous : Array (Checked env U))
    (row : Row) : Option (Checked env U) := do
  let p ← evalRule sig env U incl ord auth previous row.rule
  if row.claim = p.j then some p else none

/-- No untrusted references to current/future nodes; only verified previous
array entries exist. Claim comparison is exact before publication. -/
def check (sig : REnv) (env : VEnv) (U : Nat) (incl : eraseEnv sig ≤ env)
    (ord : env.Ordered) (auth : Authority env U) :
    List Row → Array (Checked env U) → Option (Array (Checked env U))
  | [],previous => some previous
  | row::rest,previous => do
    let p ← checkRow sig env U incl ord auth previous row
    check sig env U incl ord auth rest (previous.push p)

/-- Expected exact conclusion comes from independent task authority,
not arbitrary final row. This function returns a witness only after
exact expected identity, with context and type included. -/
def verify (sig : REnv) (env : VEnv) (U : Nat) (incl : eraseEnv sig ≤ env)
    (ord : env.Ordered) (auth : Authority env U) (rows : List Row) (expected : J) :
    Option (PLift (Holds env U expected)) := do
  let out ← check sig env U incl ord auth rows #[]
  let p ← out.back?
  if h : p.j = expected then some ⟨h ▸ p.proof⟩ else none

theorem verify_sound (h : (verify sig env U incl ord auth rows expected).isSome = true) :
    Holds env U expected := by
  cases hr : verify sig env U incl ord auth rows expected with
  | none => simp [hr] at h
  | some p => exact p.down

#print axioms leaf
#print axioms app
#print axioms lamRight
#print axioms piRight
#print axioms beta
#print axioms eta
#print axioms proofIrrel
#print axioms verify_sound
theorem checkRow_claim (h : checkRow sig env U incl ord auth previous row = some p) :
    p.j = row.claim := by
  unfold checkRow at h
  cases he : evalRule sig env U incl ord auth previous row.rule with
  | none => simp [he] at h
  | some q =>
    simp only [he] at h
    change (if row.claim = q.j then some q else none) = some p at h
    split at h
    next hh => cases h; exact hh.symm
    next => contradiction

theorem check_claims (h : check sig env U incl ord auth rows previous = some out) :
    out.toList.map Checked.j = previous.toList.map Checked.j ++ rows.map Row.claim := by
  induction rows generalizing previous out with
  | nil =>
    simp [check] at h
    subst out; simp
  | cons row rest ih =>
    simp only [check] at h
    cases he : checkRow sig env U incl ord auth previous row with
    | none => simp [he] at h
    | some p =>
      simp only [he] at h
      have hc := checkRow_claim he
      rw [ih h]
      simp [Array.toList_push,hc,List.append_assoc]

#print axioms checkRow_claim
#print axioms check_claims
end SleanTrace