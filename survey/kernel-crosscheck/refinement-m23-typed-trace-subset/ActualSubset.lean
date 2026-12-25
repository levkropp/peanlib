import RawCases
import Replay
open Lean Lean4Lean CompactDependent SleanTrace SleanCheckedSig
namespace ActualTraceSubset
def type0 : RExpr := .sort (.succ .zero)
def nty : RExpr := .const `Nat []
def termTy : RExpr := .const `Peanis.Term []
def formTy : RExpr := .const `Peanis.Form []
def theoryTy : RExpr := .const `Peanis.Theory []
def boolTy : RExpr := .const `Bool []
def arrow (a b:RExpr) : RExpr := .pi a b
def decls : List (Name×RConstant) :=
  [(`Nat,⟨0,type0⟩),(`Peanis.Term,⟨0,type0⟩),(`Peanis.Form,⟨0,type0⟩),
   (`Peanis.Theory,⟨0,type0⟩),(`Bool,⟨0,type0⟩),
   (`Nat.zero,⟨0,nty⟩),(`Nat.succ,⟨0,arrow nty nty⟩),
   (`Peanis.Term.var,⟨0,arrow nty termTy⟩),(`Peanis.Term.zero,⟨0,termTy⟩),
   (`Peanis.Term.succ,⟨0,arrow termTy termTy⟩),
   (`Peanis.Term.add,⟨0,arrow termTy (arrow termTy termTy)⟩),
   (`Peanis.Term.mul,⟨0,arrow termTy (arrow termTy termTy)⟩),
   (`Peanis.Form.bot,⟨0,formTy⟩),
   (`Peanis.Form.eq,⟨0,arrow termTy (arrow termTy formTy)⟩),
   (`Peanis.Form.mem,⟨0,arrow termTy (arrow nty formTy)⟩),
   (`Peanis.Form.imp,⟨0,arrow formTy (arrow formTy formTy)⟩),
   (`Peanis.Form.allN,⟨0,arrow formTy formTy⟩),
   (`Peanis.Form.allS,⟨0,arrow formTy formTy⟩),
   (`Peanis.Theory.pa,⟨0,theoryTy⟩),(`Peanis.Theory.aca0,⟨0,theoryTy⟩),
   (`Bool.true,⟨0,boolTy⟩),(`Bool.false,⟨0,boolTy⟩)]

def levelExpr : VLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (levelExpr u)
  | .max a b => .max (levelExpr a) (levelExpr b)
  | .imax a b => .imax (levelExpr a) (levelExpr b)
  | .param i => .param (Name.num .anonymous i)

def rawExpr : VExpr → Lean.Expr
  | .bvar i => .bvar i
  | .sort u => .sort (levelExpr u)
  | .const n ls => .const n (ls.map levelExpr)
  | .app f a => .app (rawExpr f) (rawExpr a)
  | .lam a b => .lam .anonymous (rawExpr a) (rawExpr b) .default
  | .forallE a b => .forallE .anonymous (rawExpr a) (rawExpr b) .default

open Lean in
run_cmd do
  let env ← getEnv
  for (n,c) in decls do
    let some ci := env.find? n | throwError "missing actual stock signature {n}"
    let t:=rawExpr (erase c.type)
    let .ok _ := Kernel.check env {} t | throwError "model signature ill typed {n}"
    let .ok true := Kernel.isDefEq env {} t ci.type | throwError "actual signature mismatch {n}"
    unless ci.levelParams.length==c.uvars && (← collectAxioms n).isEmpty do
      throwError "source signature dependency/arity mismatch {n}"
  logInfo m!"{decls.length} exact stock signature declarations matched and zero axioms"

structure State (env : VEnv) where
  rows : Array (Nat × Checked env 0)
  intermediate : Nat

def appendApp (env : VEnv) (f : Checked env 0) (args : List Nat)
    (prior : Array (Nat × Checked env 0)) : Option (Checked env 0) :=
  match args with
  | [] => some f
  | i::is => do
    let a ← prior[i]?
    let q ← SleanTrace.app f a.2
    appendApp env q is prior

/-- Shared actual raw value DAG, prior references only. Every expression
is independently typed by stock proof-checked model. Application children
are checked separately with exact domain / result substitution; no
untrusted raw type or equality shortcut provides type evidence. -/
def addValue (s : CheckedSig) (st : State (eraseEnv s.sig))
    (raw : RawCases.ValueRow) : Option (State (eraseEnv s.sig)) := do
  let p ← match raw.node with
    | .constant n => leaf s.sig (eraseEnv s.sig) 0 VEnv.LE.rfl [] (.const n [])
    | .nat n => leaf s.sig (eraseEnv s.sig) 0 VEnv.LE.rfl [] (.nat n)
    | .app f args => do
      let f' ← st.rows[f]?
      appendApp (eraseEnv s.sig) f'.2 args st.rows
  let cost:=match raw.node with
    | .app _ args => args.length
    | _ => 1
  return ⟨st.rows.push (raw.raw,p), st.intermediate+cost⟩

def buildValues (s : CheckedSig) : List RawCases.ValueRow →
    State (eraseEnv s.sig) → Option (State (eraseEnv s.sig))
  | [],st => some st
  | r::rs,st => do buildValues s rs (← addValue s st r)

/-- Exact P event argument/type raw IDs and both type values preserved.
Only independently typed raw argument whose type matches expected
readback is accepted. -/
def checkCase (env : VEnv) (st : State env) (c : RawCases.Case) :
    Option (Checked env 0) := do
  let a ← st.rows[c.expr]?
  let t ← st.rows[c.ty]?
  if a.1 = c.arg ∧ t.1 = c.expected ∧ a.2.j.ctx = [] ∧
      a.2.j.lhs = a.2.j.rhs ∧ t.2.j.ctx = [] ∧ t.2.j.lhs = t.2.j.rhs ∧
      a.2.j.ty = t.2.j.lhs then some a.2 else none

def runSubset : Option (Nat×Nat×Nat) := do
  let s ← build decls initial
  let st ← buildValues s RawCases.nodes ⟨#[],0⟩
  let good := RawCases.cases.filter (fun c => (checkCase (eraseEnv s.sig) st c).isSome)
  return (st.rows.size,st.intermediate,good.length)

#eval runSubset
theorem checkCase_exact {env : VEnv} (st : State env) (c : RawCases.Case)
    (p : Checked env 0) (h : checkCase env st c = some p) :
    ∃ t : Checked env 0,
      st.rows[c.expr]? = some (c.arg,p) ∧ st.rows[c.ty]? = some (c.expected,t) ∧
      p.j.ctx = [] ∧ p.j.lhs = p.j.rhs ∧ p.j.ty = t.j.lhs ∧
      env.HasType 0 [] (erase p.j.lhs) (erase t.j.lhs) := by
  unfold checkCase at h
  cases ha : st.rows[c.expr]? with
  | none => simp [ha] at h
  | some a =>
    cases ht : st.rows[c.ty]? with
    | none => simp [ha,ht] at h
    | some t =>
      simp only [ha,ht] at h
      change (if a.1 = c.arg ∧ t.1 = c.expected ∧ a.2.j.ctx = [] ∧
      a.2.j.lhs = a.2.j.rhs ∧ t.2.j.ctx = [] ∧ t.2.j.lhs = t.2.j.rhs ∧
      a.2.j.ty = t.2.j.lhs then some a.2 else none) = some p at h
      split at h
      next hh =>
        cases h
        obtain ⟨h1,h2,h3,h4,_,_,h7⟩ := hh
        refine ⟨t.2,?_,?_,h3,h4,h7,?_⟩
        · rw [← h1]
        · rw [← h2]
        · have hp := a.2.proof
          simp [Holds,h3,h4,h7] at hp
          simpa [h4,VEnv.HasType] using hp
      next => contradiction

def runPrefix (values count : Nat) : Option (Nat×Nat×Nat) := do
  let s ← build decls initial
  let st ← buildValues s (RawCases.nodes.take values) ⟨#[],0⟩
  let good := (RawCases.cases.take count).filter (fun c => (checkCase (eraseEnv s.sig) st c).isSome)
  return (st.rows.size,st.intermediate,good.length)

#eval runPrefix 64 16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix_stock_checked : runPrefix 64 16 = some (64,89,16) := by decide
#print axioms prefix_stock_checked
#print axioms checkCase_exact
end ActualTraceSubset