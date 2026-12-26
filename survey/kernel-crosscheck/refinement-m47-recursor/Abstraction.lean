import Constructor
namespace SleanInd
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def ScopedAt : Term→Nat→Prop
  | .bvar i,d => i<d
  | .app a b,d => ScopedAt a d ∧ ScopedAt b d
  | .lam a b,d | .pi a b,d => ScopedAt a d ∧ ScopedAt b (d+1)
  | .letE a b c,d => ScopedAt a d ∧ ScopedAt b d ∧ ScopedAt c (d+1)
  | .mdata _ a,d | .proj _ _ a,d => ScopedAt a d
  | _,_ => True

def firstPos (x : Nat) : List Nat→Option Nat
  | [] => none
  | a::tail => if x=a then some 0 else (firstPos x tail).map Nat.succ

theorem first_pos_lookup (x : Nat) (ls : List Nat) (i : Nat) (h : firstPos x ls=some i) :
    ls[i]?=some x := by
  induction ls generalizing i with
  | nil => simp [firstPos] at h
  | cons a tail ih =>
    by_cases he : x=a
    · simp [firstPos,he] at h
      subst i; subst x; rfl
    · simp [firstPos,he] at h
      obtain ⟨j,hj,hi⟩ := h
      subst i
      exact ih _ hj

theorem first_pos_none (x : Nat) (ls : List Nat) : firstPos x ls=none ↔ x∉ls := by
  induction ls with
  | nil => simp [firstPos]
  | cons a tail ih =>
    by_cases he : x=a
    · simp [firstPos,he]
    · simp [firstPos,he,ih]

/-- Exact reverse position, matching native rposition and n-i-1+offset.
The native checked addition requires representable indices; this model is
mathematical, and does not silently truncate unbounded natural indices. -/
def abstractLocals (locals : List Nat) (d : Nat) : Term→Term
  | .fvar x => match firstPos x locals.reverse with
    | some k => .bvar (d+k)
    | none => .fvar x
  | .app a b => .app (abstractLocals locals d a) (abstractLocals locals d b)
  | .lam a b => .lam (abstractLocals locals d a) (abstractLocals locals (d+1) b)
  | .pi a b => .pi (abstractLocals locals d a) (abstractLocals locals (d+1) b)
  | .letE a b c => .letE (abstractLocals locals d a) (abstractLocals locals d b) (abstractLocals locals (d+1) c)
  | .mdata id a => .mdata id (abstractLocals locals d a)
  | .proj n i a => .proj n i (abstractLocals locals d a)
  | a => a

/-- Opening the source-style abstracted free locals recovers the original
locally scoped body, universally (even duplicate input locals use the last
position exactly as the Rust fallback). -/
theorem instantiate_abstract_inverse (t : Term) (locals : List Nat) (d : Nat) (scope : ScopedAt t d) :
    instantiateLocals locals d (abstractLocals locals d t)=t := by
  induction t generalizing d <;> simp [ScopedAt] at scope <;> simp [abstractLocals,instantiateLocals, *]
  case fvar x =>
    cases hp : firstPos x locals.reverse with
    | none => simp [instantiateLocals]
    | some i =>
      have hg := first_pos_lookup x locals.reverse i hp
      simp [instantiateLocals,hg]
  all_goals grind

theorem abstract_scoped (t : Term) (locals : List Nat) (d : Nat) (scope : ScopedAt t d) :
    ScopedAt (abstractLocals locals d t) (d+locals.length) := by
  induction t generalizing d <;> simp [ScopedAt] at scope <;> simp [abstractLocals,ScopedAt, *]
  case bvar i => omega
  case fvar x =>
    cases hp : firstPos x locals.reverse with
    | none => simp [ScopedAt]
    | some i =>
      have hg := first_pos_lookup x locals.reverse i hp
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hg
      rw [List.length_reverse] at hi
      simp [ScopedAt,hi]
  case lam a b ha hb =>
    have hh := hb (d+1) scope.2
    rw [show d+1+locals.length=d+locals.length+1 by omega] at hh
    exact hh
  case pi a b ha hb =>
    have hh := hb (d+1) scope.2
    rw [show d+1+locals.length=d+locals.length+1 by omega] at hh
    exact hh
  case letE a b c ha hb hc =>
    have hh := hc (d+1) scope.2.2
    rw [show d+1+locals.length=d+locals.length+1 by omega] at hh
    exact hh

theorem abstract_removes_fvars (t : Term) (locals : List Nat) (d : Nat)
    (h : ∀ x∈freeNames t,x∈locals) : freeNames (abstractLocals locals d t)=[] := by
  induction t generalizing d <;> simp [freeNames] at h <;> simp [abstractLocals,freeNames, *]
  case fvar x =>
    cases hp : firstPos x locals.reverse with
    | none =>
      have hn := (first_pos_none x locals.reverse).mp hp
      exact False.elim (hn (by simpa using h))
    | some i => simp [freeNames]
  all_goals grind

structure Local where
  localId : Nat
  type : Term

def localIds (ls : List Local) : List Nat := ls.map Local.localId

def DomainsScoped (prior : List Nat) : List Local→Prop
  | [] => True
  | l::ls =>
    ScopedAt l.type 0 ∧ (∀ x∈freeNames l.type,x∈prior) ∧
      DomainsScoped (prior++[l.localId]) ls

/-- Source BlockTc.mk_binding's non-let local branch. It abstracts each
domain over its prefix, and the body over all locals before folding binders
inside-out. This is the recursor binding case; native let-local branch not
admitted here. Binder names/info are irrelevant to lexical scope and omitted. -/
def bindAbstracted (lambda : Bool) (prior : List Nat) : List Local→Term→Term
  | [],body => body
  | l::ls,body =>
    let domain := abstractLocals prior 0 l.type
    let rest := bindAbstracted lambda (prior++[l.localId]) ls body
    if lambda then .lam domain rest else .pi domain rest

def mkBinding (lambda : Bool) (ls : List Local) (body : Term) : Term :=
  bindAbstracted lambda [] ls (abstractLocals (localIds ls) 0 body)

theorem binding_scoped (lambda : Bool) (prior : List Nat) (ls : List Local) (body : Term)
    (hd : DomainsScoped prior ls) (hs : ScopedAt body (prior.length+ls.length))
    (hf : freeNames body=[]) :
    ScopedAt (bindAbstracted lambda prior ls body) prior.length ∧
      freeNames (bindAbstracted lambda prior ls body)=[] := by
  induction ls generalizing prior with
  | nil => simpa [bindAbstracted] using And.intro hs hf
  | cons l ls ih =>
    rcases hd with ⟨hd,hfree,ht⟩
    have hb := ih (prior++[l.localId]) ht (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs)
    have ha := abstract_scoped l.type prior 0 hd
    have ha' := abstract_removes_fvars l.type prior 0 hfree
    simp only [Nat.zero_add] at ha
    have hb' := hb.1
    simp at hb'
    cases lambda <;> simp [bindAbstracted,ScopedAt,freeNames,ha,ha',hb',hb.2]

theorem mk_binding_closed (lambda : Bool) (ls : List Local) (body : Term)
    (hd : DomainsScoped [] ls) (hs : ScopedAt body 0)
    (hf : ∀ x∈freeNames body,x∈localIds ls) :
    ScopedAt (mkBinding lambda ls body) 0 ∧ freeNames (mkBinding lambda ls body)=[] := by
  apply binding_scoped lambda [] ls (abstractLocals (localIds ls) 0 body) hd
  · have h := abstract_scoped body (localIds ls) 0 hs
    simpa [localIds] using h
  · exact abstract_removes_fvars body (localIds ls) 0 hf

#print axioms first_pos_lookup
#print axioms instantiate_abstract_inverse
#print axioms abstract_scoped
#print axioms abstract_removes_fvars
#print axioms mk_binding_closed
end SleanInd
