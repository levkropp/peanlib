import CoreProof
namespace CoreTyping

/-- Independent executable checker for the admitted normal, nondependent fragment.
No delta/whnf reduction; all conversion is structural equality. Applications may
have arbitrary nesting; lambdas use fresh named local slots and reject dependent results. -/
def infer (S : Signature) (G : Context) : Expr → Option Expr
  | .sort u => some (.sort (u+1))
  | .fvar x => lookup x G
  | .const c => lookup c S
  | .pi a b => do
    let .sort u ← infer S G a | none
    let .sort v ← infer S G b | none
    some (.sort (piLevel u v))
  | .lam x a body => do
    if (lookup x G).isSome then none else
      let .sort _ ← infer S G a | none
      let b ← infer S ((x,a)::G) body
      if mentions x b then none else some (.pi a b)
  | .app f a => do
    let .pi d b ← infer S G f | none
    let ta ← infer S G a
    if ta == d then some b else none

theorem infer_sound (h : infer S G e = some t) : Typing S G e t := by
  induction e generalizing G t with
  | sort u => simp [infer] at h; subst t; exact .sort
  | fvar x => exact .fvar h
  | const c => exact .const h
  | pi a b ia ib =>
    cases ha : infer S G a with
    | none => simp [infer,ha] at h
    | some atype =>
      cases atype <;> simp [infer,ha] at h
      case sort u =>
        cases hb : infer S G b with
        | none => simp [hb] at h
        | some bt =>
          cases bt <;> simp [hb] at h
          case sort v =>
            subst t
            exact .pi (ia ha) (ib hb)
  | lam x a body ia ib =>
    cases hx : lookup x G with
    | some ty => simp [infer,hx] at h
    | none =>
      cases ha : infer S G a with
      | none => simp [infer,hx,ha] at h
      | some atype =>
        cases atype <;> simp [infer,hx,ha] at h
        case sort u =>
          cases hb : infer S ((x,a)::G) body with
          | none => simp [hb] at h
          | some b =>
            cases hm : mentions x b <;> simp [hb,hm] at h
            case false =>
              subst t
              exact .lam hx (ia ha) (ib hb) hm
  | app f a fi ai =>
    cases hf : infer S G f with
    | none => simp [infer,hf] at h
    | some ft =>
      cases ft <;> simp [infer,hf] at h
      case pi d b =>
        cases ha : infer S G a with
        | none => simp [ha] at h
        | some atype =>
          by_cases he : atype = d
          · simp [ha,he] at h
            subst t
            exact .app (fi hf) (he ▸ ai ha)
          · simp [ha,he] at h

/-- A theorem is accepted only with syntactically Prop type and a matching proof type.
This is a separate verified executable model, not a claim about unrestricted Rust slean. -/
def checkTheorem (S : Signature) (expected value : Expr) : Bool :=
    infer S [] expected == some (.sort 0) && infer S [] value == some expected

theorem checkTheorem_sound (h : checkTheorem S expected value = true) :
    Typing S [] expected (.sort 0) ∧ Typing S [] value expected := by
  simp [checkTheorem] at h
  exact ⟨infer_sound h.1, infer_sound h.2⟩

/-- An axiom-free-style proposition signature: declares the type of a proposition
symbol, no inhabitants; in actual Lean this can be a separately verified inductive True. -/
def sampleSig : Signature := [(0,.sort 0)]
def sampleProp : Expr := .const 0
def sampleType : Expr := .pi sampleProp sampleProp
def sampleId : Expr := .lam 1 sampleProp (.fvar 1)
def sampleProof : Expr := .lam 2 sampleProp (.app sampleId (.fvar 2))
example : WFSignature sampleSig := .cons .nil rfl .sort
example : checkTheorem sampleSig sampleType sampleProof = true := by rfl
theorem sample_closed : Typing sampleSig [] sampleType (.sort 0) ∧
    Typing sampleSig [] sampleProof sampleType := checkTheorem_sound rfl

/-- Concrete immutable row table: successful IDs designate exact Expr values.
The default is never used by successful read-based checking. -/
abbrev Rows := List Expr
def encode (e : Expr) : Rows → Option V
  | [] => none
  | a::rest => if a == e then some 0 else (encode e rest).map Nat.succ

theorem encode_read (h : encode e rows = some i) : rows[i]? = some e := by
  induction rows generalizing i with
  | nil => simp [encode] at h
  | cons a rest ih =>
    by_cases he : a = e
    · simp [encode,he] at h
      subst i
      simp [he]
    · simp [encode,he] at h
      cases ht : encode e rest with
      | none => simp [ht] at h
      | some j =>
        simp [ht] at h
        subst i
        simpa using ih ht

theorem encode_exists (h : e ∈ rows) : ∃ i, encode e rows = some i := by
  induction rows with
  | nil => simp at h
  | cons a rest ih =>
    by_cases he : a = e
    · exact ⟨0,by simp [encode,he]⟩
    · have hm : e ∈ rest := by
        simpa [List.mem_cons,Ne.symm he] using h
      obtain ⟨i,hi⟩ := ih hm
      exact ⟨i+1,by simp [encode,he,hi]⟩

def readRep (rows : Rows) (v : V) : Expr := (rows[v]?).getD (.sort 0)

theorem encoded_rep (h : encode e rows = some i) : readRep rows i = e := by
  simp [readRep, encode_read h]

theorem rep_pi_read (h : readRep rows p = .pi a b) : rows[p]? = some (.pi a b) := by
  cases hr : rows[p]? with
  | none => simp [readRep,hr] at h
  | some t => simp [readRep,hr] at h; simp [h]

def concreteCheck (rows : Rows) (S : Signature) (G : Context) (v : V) : Option V := do
  let e ← rows[v]?
  let t ← infer S G e
  encode t rows

def concretePi (rows : Rows) (v : V) : Option V :=
  match rows[v]? with
  | some (.pi _ _) => some v
  | _ => none

def concreteDom (rows : Rows) (p : V) : Option V :=
  match rows[p]? with
  | some (.pi a _) => encode a rows
  | _ => none

def concreteInst (rows : Rows) (p : V) (_a : V) : Option V :=
  match rows[p]? with
  | some (.pi _ b) => encode b rows
  | _ => none

def concreteEq (rows : Rows) (_mode : Bool) (a b : V) : Option Bool := do
  let x ← rows[a]?
  let y ← rows[b]?
  some (x == y)

def concreteAPI (rows : Rows) (S : Signature) (G : Context) : API where
  rep := readRep rows
  checkV := concreteCheck rows S G
  ensurePi := concretePi rows
  dom := concreteDom rows
  inst := concreteInst rows
  eagerArg := fun _ => false
  eagerMode := false
  defEq := concreteEq rows

theorem concreteCheck_sound (h : concreteCheck rows S G v = some t) :
    Typing S G (readRep rows v) (readRep rows t) := by
  unfold concreteCheck at h
  cases hv : rows[v]? with
  | none => simp [hv] at h
  | some e =>
    cases ht : infer S G e with
    | none => simp [hv,ht] at h
    | some ty =>
      have he : encode ty rows = some t := by simpa [hv,ht] using h
      rw [encoded_rep he]
      simpa [readRep,hv] using infer_sound ht

theorem concreteEq_sound (h : concreteEq rows mode a b = some true) :
    readRep rows a = readRep rows b := by
  unfold concreteEq at h
  cases ha : rows[a]? with
  | none => simp [ha] at h
  | some x =>
    cases hb : rows[b]? with
    | none => simp [ha,hb] at h
    | some y =>
      simp [ha,hb] at h
      subst y
      simp [readRep,ha,hb]

/-- All abstract API success contracts are now discharged for this concrete,
immutable, no-reduction, no-cache normal fragment. No external type-oracle premise. -/
theorem concreteAPI_sound (hs : WFSignature S) (hg : WFContext S G) :
    SoundAPI S G (concreteAPI rows S G) := by
  refine ⟨hs,hg,?_,?_,?_,?_,?_⟩
  · intro v t h; exact concreteCheck_sound h
  · intro ft p h
    change concretePi rows ft = some p at h
    cases hf : rows[ft]? with
    | none => simp [concretePi,hf] at h
    | some v =>
      cases v <;> simp [concretePi,hf] at h
      case pi a b =>
        subst p
        exact ⟨a,b,by simp [concreteAPI,readRep,hf],by simp [concreteAPI,readRep,hf]⟩
  · intro p a b d hp hd
    change concreteDom rows p = some d at hd
    have hr := rep_pi_read hp
    have he : encode a rows = some d := by simpa [concreteDom,hr] using hd
    exact encoded_rep he
  · intro p a b v t hp ht
    change concreteInst rows p v = some t at ht
    have hr := rep_pi_read hp
    have he : encode b rows = some t := by simpa [concreteInst,hr] using ht
    exact encoded_rep he
  · intro mode a b h
    exact concreteEq_sound (mode:=mode) h

/-- End-to-end concrete application model of source check_arg_v + suffix path,
with all typing/ensure_pi/dom/inst/defeq helper contracts discharged. -/
theorem concreteSpine_sound (hs : WFSignature S) (hg : WFContext S G)
    (ht : concreteCheck rows S G head = some ft)
    (ha : appSuffix (concreteAPI rows S G) keep ft args = some result) :
    Typing S G (apps (readRep rows head) (args.map (readRep rows))) (readRep rows result) :=
  checkSpine_sound (concreteAPI_sound hs hg) ht ha

/-- Concrete table closure required for direct n.d reads on closure Pi.
Unlike arbitrary representation hypotheses, this is executable and checkable. -/
def closedRows (rows : Rows) : Bool :=
  rows.all fun
    | .pi a b => rows.contains a && rows.contains b
    | _ => true

theorem closedRows_domain (h : closedRows rows = true) (hm : Expr.pi a b ∈ rows) :
    a ∈ rows := by
  unfold closedRows at h
  rw [List.all_eq_true] at h
  have hh := h (.pi a b) hm
  simp at hh
  exact hh.1

def concreteFast (rows : Rows) (S : Signature) (G : Context) (tag : Bool) : FastAPI where
  api := concreteAPI rows S G
  tagPi := fun _ => tag
  replaceDomainEmpty := concreteDom rows
  bindReplaceBody := concreteInst rows
  closureDomain := fun p => (concreteDom rows p).getD 0
  readAndPushEvalBody := concreteInst rows

/-- Both source branches on a concrete nondependent representation:
empty replacement and typed bind cannot change domain/codomain;
ordinary closure evaluation is the same codomain in this fragment. -/
theorem concreteFast_sound (hs : WFSignature S) (hg : WFContext S G)
    (hc : closedRows rows = true) : SoundFast S G (concreteFast rows S G tag) := by
  have sound : SoundAPI S G (concreteAPI rows S G) := concreteAPI_sound hs hg
  refine ⟨sound,?_,?_,?_,?_⟩
  · intro p a b d hp hd
    exact sound.domain p a b d hp hd
  · intro p a b v t hp ht
    exact sound.instantiate p a b v t hp ht
  · intro p a b hp
    have hr := rep_pi_read hp
    have hm : Expr.pi a b ∈ rows := List.mem_of_getElem? hr
    obtain ⟨d,hd⟩ := encode_exists (closedRows_domain hc hm)
    have he : concreteDom rows p = some d := by simp [concreteDom,hr,hd]
    change readRep rows ((concreteDom rows p).getD 0) = a
    simp [he,encoded_rep hd]
  · intro p a b v t hp ht
    exact sound.instantiate p a b v t hp ht

/-- Concrete, closed executable source-linked fast application *theorem* gate.
There are no abstract evaluator/conversion/oracle contracts remaining.
Still a separate safe fragment model, not compiled original Rust. -/
def checkFastTheorem (rows : Rows) (S : Signature) (tag : Bool)
    (head arg : V) (expected : Expr) : Bool :=
  closedRows rows && (infer S [] expected == some (.sort 0)) &&
    match fastSingle (concreteFast rows S [] tag) head arg with
    | none => false
    | some t => readRep rows t == expected

theorem checkFastTheorem_sound (hs : WFSignature S)
    (accept : checkFastTheorem rows S tag head arg expected = true) :
    Typing S [] expected (.sort 0) ∧
      Typing S [] (.app (readRep rows head) (readRep rows arg)) expected := by
  simp [checkFastTheorem] at accept
  obtain ⟨⟨hr,he⟩,hresult⟩ := accept
  cases h : fastSingle (concreteFast rows S [] tag) head arg with
  | none => simp [h] at hresult
  | some t =>
    simp [h] at hresult
    have hty := fastSingle_sound (concreteFast_sound (tag:=tag) hs .nil hr) h
    change Typing S [] (.app (readRep rows head) (readRep rows arg)) (readRep rows t) at hty
    rw [hresult] at hty
    exact ⟨infer_sound he,hty⟩

/-- Closed proposition proof: apply an identity on (P -> P) to the closed
identity on P. No inhabitant of P is assumed. Both source Pi paths accepted. -/
def sampleHead : Expr := .lam 3 sampleType (.fvar 3)
def sampleRows : Rows :=
  [sampleProp,sampleType,.pi sampleType sampleType,sampleHead,sampleId,.sort 0]
example : checkFastTheorem sampleRows sampleSig false 3 4 sampleType = true := by rfl
example : checkFastTheorem sampleRows sampleSig true 3 4 sampleType = true := by rfl
theorem sample_fast_closed :
    Typing sampleSig [] sampleType (.sort 0) ∧
      Typing sampleSig [] (.app sampleHead sampleId) sampleType := by
  have hs : WFSignature sampleSig := .cons .nil rfl .sort
  exact checkFastTheorem_sound (rows:=sampleRows) (tag:=false) (head:=3) (arg:=4) hs rfl
example : checkFastTheorem sampleRows sampleSig false 3 0 sampleType = false := by rfl

#print axioms closedRows_domain
#print axioms concreteFast_sound
#print axioms checkFastTheorem_sound
#print axioms sample_fast_closed
#print axioms encode_read
#print axioms encode_exists
#print axioms concreteCheck_sound
#print axioms concreteEq_sound
#print axioms concreteAPI_sound
#print axioms concreteSpine_sound
#print axioms infer_sound
#print axioms checkTheorem_sound
#print axioms sample_closed
end CoreTyping