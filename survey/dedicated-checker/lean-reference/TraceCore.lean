import Peanis.Checked
open Peanis
namespace PeanisMeta.TraceCore
set_option genInjectivity false
set_option backward.match.sparseCases false

/- A proposed compact PA proof trace. Every row states its exact judgment;
   child indices can refer only to previously accepted rows. Proof fields
   are in Prop and erased by the Lean compiler. The returned reconstructed
   certificate still has the original Peanis syntax, not a new axiom. -/
structure Judgment where
  ctx : List Form
  goal : Form
  deriving DecidableEq

inductive Rule where
  | hyp
  | law (l : Law)
  | intro (child : Nat)
  | app (middle : Form) (function argument : Nat)
  | dne (child : Nat)
  | genN (child : Nat)
  | specN (body : Form) (t : Peanis.Term) (child : Nat)
  | subst (body : Form) (a b : Peanis.Term) (eqChild bodyChild : Nat)
  | ind (body : Form)

structure Row where
  judgment : Judgment
  rule : Rule

structure Accepted where
  judgment : Judgment
  certificate : Proof
  correct : check .pa judgment.ctx judgment.goal certificate = true

/-- Exact claim lookup; absent, future or wrong-context references reject. -/
def fetch (prior : Array Accepted) (i : Nat) (j : Judgment) :
    Option { d : Proof // check .pa j.ctx j.goal d = true } := do
  let e ← prior[i]?
  if h : e.judgment = j then
    return ⟨e.certificate, h ▸ e.correct⟩
  else none

private theorem castGoal {g : List Form} {p q : Form} {d : Proof}
    (h : p = q) (ok : check .pa g q d = true) : check .pa g p d = true := by
  cases h
  exact ok

open PeanisMeta.Checked in
def step (prior : Array Accepted) (row : Row) : Option Accepted := do
  let g := row.judgment.ctx
  let p := row.judgment.goal
  match row.rule with
  | .hyp =>
    letI := Peanis.decHyp p g
    if h : p ∈ g then
      return ⟨row.judgment, .hyp, hypOk g p h⟩
    else none
  | .law l =>
    if h : p = l.claim then
      return ⟨row.judgment, .law l, castGoal h (lawOk g l)⟩
    else none
  | .intro i =>
    match hp : p with
    | .imp q r =>
      if hq : Theory.pa.permits q then
        let c ← fetch prior i ⟨q :: g,r⟩
        return ⟨row.judgment, .intro c.val, castGoal hp (introOk g q r c.val hq c.property)⟩
      else none
    | _ => none
  | .app q i k =>
    if hq : Theory.pa.permits q then
      let f ← fetch prior i ⟨g,.imp q p⟩
      let a ← fetch prior k ⟨g,q⟩
      return ⟨row.judgment,.app q f.val a.val,appOk g q p f.val a.val hq f.property a.property⟩
    else none
  | .dne i =>
    let c ← fetch prior i ⟨g,p.neg.neg⟩
    return ⟨row.judgment,.dne c.val,dneOk g p c.val c.property⟩
  | .genN i =>
    match hp : p with
    | .allN q =>
      let c ← fetch prior i ⟨g.map Form.upN,q⟩
      return ⟨row.judgment,.genN c.val,castGoal hp (genOk g q c.val c.property)⟩
    | _ => none
  | .specN q t i =>
    if hq : Theory.pa.permits q then
      if hp : p = q.atN t then
        let c ← fetch prior i ⟨g,.allN q⟩
        return ⟨row.judgment,.specN q t c.val,castGoal hp (specOk g q t c.val hq c.property)⟩
      else none
    else none
  | .subst q a b i k =>
    if hq : Theory.pa.permits q then
      if hp : p = q.atN b then
        let e ← fetch prior i ⟨g,.eq a b⟩
        let d ← fetch prior k ⟨g,q.atN a⟩
        return ⟨row.judgment,.subst q a b e.val d.val,castGoal hp (substOk g q a b e.val d.val hq e.property d.property)⟩
      else none
    else none
  | .ind q =>
    if hq : Theory.pa.permits q then
      if ha : q.arith then
        if hp : p = q.inductionAx then
          return ⟨row.judgment,.ind q,castGoal hp (indOk g q hq ha)⟩
        else none
      else none
    else none

def appendStep (prior : Array Accepted) (row : Row) : Option (Array Accepted) := do
  let e ← step prior row
  return prior.push e

def verify (target : Form) (rows : Array Row) :
    Option { d : Proof // accept .pa target d = true } := do
  let prior ← rows.foldlM appendStep #[]
  if prior.isEmpty then none else
    let c ← fetch prior (prior.size - 1) ⟨[],target⟩
    if hsc : target.scoped 0 0 then
      if hp : Theory.pa.permits target then
        return ⟨c.val, PeanisMeta.Checked.acceptOk target c.val hsc hp c.property⟩
      else none
    else none

theorem verifiedIsPA (target : Form) (rows : Array Row)
    (r : {d : Proof // accept .pa target d = true}) (_h : verify target rows = some r) :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨r.val,r.property⟩

theorem verifiedSound (target : Form) (rows : Array Row)
    (r : {d : Proof // accept .pa target d = true}) (_h : verify target rows = some r) (env : Env) :
    Holds env target := accept_sound r.property env

open Lean in
run_cmd do
  let env ← getEnv
  let some info := env.find? ``step | throwError "step missing"
  if let some value := info.value? then
    for name in value.getUsedConstants do
      unless (← collectAxioms name).isEmpty do
        logInfo m!"{name}: {← collectAxioms name}"
#print axioms fetch
#print axioms step
#print axioms appendStep
#print axioms verify
#print axioms verifiedIsPA
#print axioms verifiedSound
end PeanisMeta.TraceCore

namespace PeanisMeta.TraceCore
open Peanis Lean
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 16384

private def finishRow (rows : Array Row) (g : List Form) (p : Form) (r : Rule) :
    Array Row × Nat := (rows.push ⟨⟨g,p⟩,r⟩,rows.size)

/-- Untrusted lowering from the original primitive proof tree. It does
not verify or grant credit: only verify validates the resulting rows. -/
def encode (g : List Form) (p : Form) (rows : Array Row) :
    Proof → Option (Array Row × Nat)
  | .hole => none
  | .hyp => some (finishRow rows g p .hyp)
  | .law l => some (finishRow rows g p (.law l))
  | .intro d => do
    let .imp q r := p | none
    let (rs,i) ← encode (q :: g) r rows d
    return finishRow rs g p (.intro i)
  | .app q f x => do
    let (rs,i) ← encode g (.imp q p) rows f
    let (rs,k) ← encode g q rs x
    return finishRow rs g p (.app q i k)
  | .dne d => do
    let (rs,i) ← encode g p.neg.neg rows d
    return finishRow rs g p (.dne i)
  | .genN d => do
    let .allN q := p | none
    let (rs,i) ← encode (g.map Form.upN) q rows d
    return finishRow rs g p (.genN i)
  | .genS _ => none
  | .specN q t d => do
    let (rs,i) ← encode g (.allN q) rows d
    return finishRow rs g p (.specN q t i)
  | .specS .. => none
  | .subst q a b e d => do
    let (rs,i) ← encode g (.eq a b) rows e
    let (rs,k) ← encode g (q.atN a) rs d
    return finishRow rs g p (.subst q a b i k)
  | .ind q => some (finishRow rows g p (.ind q))
  | .comp _ => none

def verifyOriginal (target : Form) (certificate : Proof) : Bool :=
  match encode [] target #[] certificate with
  | none => false
  | some (rows,root) =>
    match verify target rows, Direct.reifyInputs target certificate with
    | some result,some raw =>
      root + 1 == rows.size &&
        Direct.reifyInputs target result.val == some raw
    | _,_ => false

#eval show IO Unit from do
  let p : Form := .eq .zero .zero
  let j : Judgment := ⟨[],p⟩
  let good : Row := ⟨j,.law (.refl .zero)⟩
  let wrong : Row := ⟨j,.law (.refl (.succ .zero))⟩
  let future : Row := ⟨j,.dne 1⟩
  let missing : Row := ⟨j,.hyp⟩
  let openGoal : Form := .eq (.var 0) (.var 0)
  let openRow : Row := ⟨⟨[],openGoal⟩,.law (.refl (.var 0))⟩
  let shifted : Row := ⟨⟨[.bot],p⟩,.law (.refl .zero)⟩
  unless (verify p #[good]).isSome && (verify p #[wrong]).isNone &&
      (verify p #[future,good]).isNone && (verify p #[missing]).isNone &&
      (verify openGoal #[openRow]).isNone && (verify p #[shifted]).isNone &&
      (verify p #[]).isNone && !verifyOriginal .bot .hole &&
      verifyOriginal p (.law (.refl .zero)) do
    throw (IO.userError "dedicated trace checker failed validity regression")

def benchmark (target cert : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "bad target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "bad cert data"
  let t0 ← IO.monoMsNow
  let legacy := Peanis.accept .pa p d
  let t1 ← IO.monoMsNow
  let some (rows,root) := encode [] p #[] d | throwError "trace encoding failed"
  let t2 ← IO.monoMsNow
  let some accepted := verify p rows | throwError "trace checking failed"
  let t3 ← IO.monoMsNow
  let some (te,de) := Direct.reifyInputs p accepted.val | throwError "reconstruct failed"
  unless legacy && root + 1 == rows.size && te == rawTarget && de == rawCert do
    throwError "trace did not recover original exact constructor data"
  let t4 ← IO.monoMsNow
  logInfo m!"trace rows {rows.size}, compiled reference accept {t1-t0}ms, tree-to-trace {t2-t1}ms, trace validate {t3-t2}ms, raw identity {t4-t3}ms; exact accepted certificate"
end PeanisMeta.TraceCore

