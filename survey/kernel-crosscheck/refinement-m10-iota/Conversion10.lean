import CompactNat
import Lean4Lean.Theory.Typing.Lemmas
namespace TypedConversion
open Lean4Lean RestrictedDependent CompactDependent

structure RDef where
  uvars : Nat
  type : RExpr
  body : RExpr

structure CheckEnv where
  sig : REnv
  defs : Name → Option RDef

def equation (c : Name) (d : RDef) : VDefEq :=
  ⟨d.uvars, .const c (VLevel.params d.uvars), erase d.body, erase d.type⟩

def semantics (C : CheckEnv) : VEnv where
  constants := (eraseEnv C.sig).constants
  defeqs q := ∃ c d, C.defs c = some d ∧ q = equation c d

theorem includeSig (C : CheckEnv) : eraseEnv C.sig ≤ semantics C := by
  constructor
  · intro n t h; exact h
  · intro d h; exact False.elim h

abbrev Typing (C : CheckEnv) (u : Nat) (g : List RExpr) (e t : RExpr) :=
  (semantics C).HasType u (g.map erase) (erase e) (erase t)
abbrev EqProof (C : CheckEnv) (u : Nat) (g : List RExpr) (e e' t : RExpr) :=
  (semantics C).IsDefEq u (g.map erase) (erase e) (erase e') (erase t)

def changeSortType (C : CheckEnv) (u : Nat) (g : List RExpr)
    (e e' t t' : RExpr) (p : EqProof C u g e e' t) :
    Option (PLift (EqProof C u g e e' t')) :=
  if h : t = t' then some ⟨h ▸ p⟩
  else
    match ht : t, ht' : t' with
    | .sort l,.sort m =>
      if hl : l.WF u then
        if hm : m.WF u then
          if he : l ≈ m then
            some ⟨by rw [ht,ht'] at *; exact .defeqDF (.sortDF hl hm he) p⟩
          else none
        else none
      else none
    | _,_ => none

/-- Independently inferred structural typing, allowing semantically equal
    universe sorts, rather than comparing their syntax. -/
def checked (C : CheckEnv) (u : Nat) (g : List RExpr) (e t : RExpr) :
    Option (PLift (Typing C u g e t)) :=
  match h : inferR C.sig u g e with
  | none => none
  | some s => changeSortType C u g e e s t ((inferR_sound h).mono (includeSig C))
/-- Delta rule exactly for an available equation, with arity and universe
scope enforced, then capture-free positional instantiation. Availability itself
must be established by baseline authentication or prior checked definition. -/
theorem delta_eq {C : CheckEnv} (hc : C.defs c = some d)
    (hl : ls.length = d.uvars) (hw : levelsWF u ls = true) :
    EqProof C u g (.const c ls) (instL ls d.body) (instL ls d.type) := by
  have hdf : (semantics C).defeqs (equation c d) := ⟨c,d,hc,rfl⟩
  have h := VEnv.IsDefEq.extra (Γ:=g.map erase) hdf (levelsWF_sound hw) hl
  simp only [equation,VExpr.instL,VLevel.inst_map_id hl] at h
  simpa [EqProof,erase,erase_instL] using h

structure Reduction (C : CheckEnv) (u : Nat) (g : List RExpr) (e t : RExpr) where
  next : RExpr
  proof : EqProof C u g e next t

/-- Root delta step, proof carrying. -/
def deltaStep (C : CheckEnv) (u : Nat) (g : List RExpr)
    (c : Name) (ls : List VLevel) (t : RExpr) :
    Option (Reduction C u g (.const c ls) t) :=
  match hc : C.defs c with
  | none => none
  | some d =>
    if hl : ls.length = d.uvars then
      if hw : levelsWF u ls = true then
        if ht : instL ls d.type = t then
          some ⟨instL ls d.body, ht ▸ delta_eq (g:=g) hc hl hw⟩
        else none
      else none
    else none

/-- Beta and congruence certificate constructors. -/
theorem beta_eq (hb : Typing C u (A::g) body B) (ha : Typing C u g a A) :
    EqProof C u g (.app (.lam A body) a) (inst a body 0) (inst a B 0) := by
  simp only [EqProof,erase,erase_inst]
  exact .beta hb ha

theorem app_eq (hf : EqProof C u g f f' (.pi A B)) (ha : EqProof C u g a a' A) :
    EqProof C u g (.app f a) (.app f' a') (inst a B 0) := by
  simp only [EqProof,erase,erase_inst]
  exact .appDF hf ha

/-- Typed head reduction: constants are reduced only from admitted equations;
    application descends into head and uses typed congruence; beta is direct.
    No unfolding of unadmitted constants or other operations. -/
def headStep (C : CheckEnv) (u : Nat) (g : List RExpr) :
    (e t : RExpr) → Option (Reduction C u g e t)
  | .const c ls,t => deltaStep C u g c ls t
  | .app f a,t => do
    let .pi A B ← inferR C.sig u g f | none
    let ha ← checked C u g a A
    match hf : f with
    | .lam A0 body =>
      if he : A0 = A then do
        let hb ← checked C u (A::g) body B
        have p : EqProof C u g (.app f a) (inst a body 0) (inst a B 0) := by rw [hf,he]; exact beta_eq hb.down ha.down
        let q ← changeSortType C u g (.app f a) (inst a body 0) (inst a B 0) t p
        some ⟨inst a body 0,q.down⟩
      else none
    | _ =>
      let pf ← headStep C u g f (.pi A B)
      let q ← changeSortType C u g (.app f a) (.app pf.next a) (inst a B 0) t (app_eq pf.proof ha.down)
      some ⟨.app pf.next a,q.down⟩
  | _,_ => none

/-- Deterministic bounded equality evidence. Left step, then right step, then
same-head congruence. Every successful result contains an independent typed
declarative equality proof. Fuel exhaustion declines. -/
def conv (C : CheckEnv) (u : Nat) (g : List RExpr) :
    Nat → (e e' t : RExpr) → Option (PLift (EqProof C u g e e' t))
  | 0, _, _, _ => none
  | fuel+1,e,e',t =>
    if h : e = e' then
      match checked C u g e t with
      | some p => some ⟨h ▸ p.down⟩
      | none => none
    else
      match headStep C u g e t with
      | some p =>
        match conv C u g fuel p.next e' t with
        | some q => some ⟨.trans p.proof q.down⟩
        | none => none
      | none =>
        match headStep C u g e' t with
        | some p =>
          match conv C u g fuel e p.next t with
          | some q => some ⟨.trans q.down (.symm p.proof)⟩
          | none => none
        | none =>
          match e,e' with
          | .app f a,.app f' a' => do
            let .pi A B ← inferR C.sig u g f | none
            if ht : inst a B 0 = t then do
              let pf ← conv C u g fuel f f' (.pi A B)
              let pa ← conv C u g fuel a a' A
              some ⟨ht ▸ app_eq pf.down pa.down⟩
            else none
          | .pi A B,.pi A' B' => do
            let .sort l ← inferR C.sig u g A | none
            let .sort m ← inferR C.sig u (A::g) B | none
            let pa ← conv C u g fuel A A' (.sort l)
            let pb ← conv C u (A::g) fuel B B' (.sort m)
            have p : EqProof C u g (.pi A B) (.pi A' B') (.sort (.imax l m)) :=
              .forallEDF pa.down pb.down
            changeSortType C u g (.pi A B) (.pi A' B') (.sort (.imax l m)) t p
          | .sort l,.sort m =>
            if hl : l.WF u then
              if hm : m.WF u then
                if he : l ≈ m then
                  if ht : RExpr.sort (.succ l) = t then
                    some ⟨ht ▸ VEnv.IsDefEq.sortDF hl hm he⟩
                  else none
                else none
              else none
            else none
          | _,_ => none

theorem conv_sound (_h : conv C u g fuel e e' t = some p) : EqProof C u g e e' t := p.down

/-- Successful executable inference carries its independent typing judgment. -/
structure InferResult (C : CheckEnv) (u : Nat) (g : List RExpr) (e : RExpr) where
  type : RExpr
  proof : Typing C u g e type

def structuralResult (C : CheckEnv) (u : Nat) (g : List RExpr) (e : RExpr) :
    Option (InferResult C u g e) :=
  match h : inferR C.sig u g e with
  | none => none
  | some t => some ⟨t,(inferR_sound h).mono (includeSig C)⟩

def convertArgument (C : CheckEnv) (u : Nat) (g : List RExpr) (fuel : Nat)
    (e A : RExpr) (actual : InferResult C u g e) :
    Option (PLift (Typing C u g e A)) :=
  if ht : actual.type = A then some ⟨ht ▸ actual.proof⟩
  else do
    let .sort l ← inferR C.sig u g actual.type | none
    let eq ← conv C u g fuel actual.type A (.sort l)
    some ⟨.defeqDF eq.down actual.proof⟩

structure PiReduction (C : CheckEnv) (u : Nat) (g : List RExpr) (T : RExpr) (l : VLevel) where
  domain : RExpr
  body : RExpr
  eq : EqProof C u g T (.pi domain body) (.sort l)

/-- Proof-producing weak head forcing of Pi in the delta/beta-only fragment. -/
def typeToPi (C : CheckEnv) (u : Nat) (g : List RExpr) (l : VLevel) :
    Nat → (T : RExpr) → Option (PiReduction C u g T l)
  | 0,_ => none
  | fuel+1,.pi A B => do
    let p ← checked C u g (.pi A B) (.sort l)
    some ⟨A,B,p.down⟩
  | fuel+1,T => do
    let s ← headStep C u g T (.sort l)
    let p ← typeToPi C u g l fuel s.next
    some ⟨p.domain,p.body,.trans s.proof p.eq⟩

structure ForcedPi (C : CheckEnv) (u : Nat) (g : List RExpr) (e : RExpr) where
  domain : RExpr
  body : RExpr
  proof : Typing C u g e (.pi domain body)

def forcePi (C : CheckEnv) (u : Nat) (g : List RExpr) (fuel : Nat)
    (e : RExpr) (h : InferResult C u g e) : Option (ForcedPi C u g e) :=
  match ht : h.type with
  | .pi A B => some ⟨A,B,ht ▸ h.proof⟩
  | T => do
    let .sort l ← inferR C.sig u g T | none
    let p ← typeToPi C u g l fuel T
    some ⟨p.domain,p.body,.defeqDF p.eq (ht ▸ h.proof)⟩

/-- Deterministic dependent core inference with typed conversion in application
domains. Fuel exhaustion rejects. Other reduction needs remain fail-closed. -/
def inferC (C : CheckEnv) (u : Nat) (g : List RExpr) :
    Nat → (e : RExpr) → Option (InferResult C u g e)
  | 0,_ => none
  | fuel+1,(.app f a) => do
    let hf ← inferC C u g fuel f
    let pf ← forcePi C u g fuel f hf
    let ha ← inferC C u g fuel a
    let pa ← convertArgument C u g fuel a pf.domain ha
    some ⟨inst a pf.body 0,app_eq pf.proof pa.down⟩
  | fuel+1,(.lam A body) => do
    let ha ← inferC C u g fuel A
    match haTy : ha.type with
    | .sort l =>
      let hb ← inferC C u (A::g) fuel body
      have pa : Typing C u g A (.sort l) := haTy ▸ ha.proof
      some ⟨.pi A hb.type,.lamDF pa hb.proof⟩
    | _ => none
  | fuel+1,(.pi A B) => do
    let ha ← inferC C u g fuel A
    match haTy : ha.type with
    | .sort l =>
      let hb ← inferC C u (A::g) fuel B
      match hbTy : hb.type with
      | .sort m =>
        have pa : Typing C u g A (.sort l) := haTy ▸ ha.proof
        have pb : Typing C u (A::g) B (.sort m) := hbTy ▸ hb.proof
        some ⟨.sort (.imax l m),.forallEDF pa pb⟩
      | _ => none
    | _ => none
  | _+1,e => structuralResult C u g e

/-- Fast path uses fully verified structural inference; fall back to proof-carrying
conversion only if needed. No trust in a cached result. -/
def inferAuto (C : CheckEnv) (u : Nat) (g : List RExpr) (fuel : Nat) (e : RExpr) :
    Option (InferResult C u g e) :=
  match structuralResult C u g e with
  | some r => some r
  | none => inferC C u g fuel e

/-- Actual new-definition admission certificate. Name freshness, type formation,
body typing must all succeed *before* adding its signature/equation. -/
structure DefAdmission (C : CheckEnv) (c : Name) (d : RDef) where
  freshSig : C.sig c = none
  freshDef : C.defs c = none
  level : VLevel
  typeProof : Typing C d.uvars [] d.type (.sort level)
  valueProof : Typing C d.uvars [] d.body d.type

def admitDefinition (C : CheckEnv) (fuel : Nat) (c : Name) (d : RDef) :
    Option (DefAdmission C c d) :=
  if hS : C.sig c = none then
    if hD : (C.defs c).isNone then do
      let ht ← inferAuto C d.uvars [] fuel d.type
      match hTy : ht.type with
      | .sort l =>
        let hv ← inferAuto C d.uvars [] fuel d.body
        let pv ← convertArgument C d.uvars [] fuel d.body d.type hv
        have hD' : C.defs c = none := by cases hh : C.defs c <;> simp_all
        some ⟨hS,hD',l,hTy ▸ ht.proof,pv.down⟩
      | _ => none
    else none
  else none

def addAdmitted (C : CheckEnv) (c : Name) (d : RDef)
    (_ : DefAdmission C c d) : CheckEnv where
  sig := fun n => if n=c then some ⟨d.uvars,d.type⟩ else C.sig n
  defs := fun n => if n=c then some d else C.defs n

theorem admitted_mono (a : DefAdmission C c d) :
    semantics C ≤ semantics (addAdmitted C c d a) := by
  constructor
  · intro n v h
    by_cases he : n=c
    · subst n
      simp [semantics,eraseEnv,a.freshSig] at h
    · simpa [semantics,eraseEnv,addAdmitted,he] using h
  · intro q h
    obtain ⟨n,d',hd,he⟩ := h
    by_cases hn : n=c
    · subst n
      simp [a.freshDef] at hd
    · exact ⟨n,d',by simp [addAdmitted,hn,hd],he⟩

/-- Theorem admission has an independently checked Prop type and proof; the
opaque signature is added without a delta equation, a conservative choice. -/
structure ThmAdmission (C : CheckEnv) (c : Name) (d : RDef) : Type where
  freshSig : C.sig c = none
  freshDef : C.defs c = none
  propProof : Typing C d.uvars [] d.type (.sort .zero)
  valueProof : Typing C d.uvars [] d.body d.type

def admitTheorem (C : CheckEnv) (fuel : Nat) (c : Name) (d : RDef) :
    Option (ThmAdmission C c d) :=
  if hS : C.sig c = none then
    if hD : (C.defs c).isNone then do
      let ht ← inferAuto C d.uvars [] fuel d.type
      match hTy : ht.type with
      | .sort l =>
        if hl : l.WF d.uvars then
          if hz : l ≈ .zero then do
            let hv ← inferAuto C d.uvars [] fuel d.body
            let pv ← convertArgument C d.uvars [] fuel d.body d.type hv
            have hD' : C.defs c = none := by cases hh : C.defs c <;> simp_all
            have ht' : Typing C d.uvars [] d.type (.sort l) := hTy ▸ ht.proof
            have he : (semantics C).IsDefEq d.uvars [] (.sort l) (.sort .zero) (.sort (.succ l)) :=
              .sortDF hl trivial hz
            some ⟨hS,hD',.defeqDF he ht',pv.down⟩
          else none
        else none
      | _ => none
    else none
  else none

def addThm (C : CheckEnv) (c : Name) (d : RDef) (_ : ThmAdmission C c d) : CheckEnv where
  sig := fun n => if n=c then some ⟨d.uvars,d.type⟩ else C.sig n
  defs := C.defs

theorem addThm_mono (a : ThmAdmission C c d) : semantics C ≤ semantics (addThm C c d a) := by
  constructor
  · intro n v h
    by_cases he : n=c
    · subst n
      simp [semantics,eraseEnv,a.freshSig] at h
    · simpa [semantics,eraseEnv,addThm,he] using h
  · intro q h; exact h

#print axioms admitTheorem
#print axioms addThm_mono
#print axioms typeToPi
#print axioms forcePi
#print axioms structuralResult
#print axioms convertArgument
#print axioms inferC
#print axioms admitDefinition
#print axioms admitted_mono
#print axioms includeSig
#print axioms delta_eq
#print axioms beta_eq
#print axioms app_eq
#print axioms headStep
#print axioms conv
#print axioms conv_sound
end TypedConversion