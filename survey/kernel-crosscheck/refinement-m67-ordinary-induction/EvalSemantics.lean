import MemoSource
import ClosureLink
namespace RustEval
open Lean4Lean RustApp RustTypedReadback SleanMetadata
set_option maxHeartbeats 8000000
structure EvalKey where
  expr : Nat
  env : Nat
  sub : Nat
deriving DecidableEq
structure EvalDb where
  expr : Nat→Option (RawExpr × List Nat)
  env : Nat→Option PartialEnv
  sub : Nat→Option (List VLevel)
def envFor (db : EvalDb) (i : Nat) : Option PartialEnv :=
  if i=0 then some [] else db.env i
def evalExpected (db : EvalDb) (k : EvalKey) : Option VExpr := do
  let (raw,ps) ← db.expr k.expr
  let e ← toVExpr ps raw
  let us ← db.sub k.sub
  let env ← envFor db k.env
  evalReadback env (e.instL us)
def closeKey (k : EvalKey) : EvalKey := {k with env:=0}

theorem reads_instL (e : VExpr) (us : List VLevel) (i : Nat) :
    readsV (e.instL us) i=readsV e i := by
  induction e generalizing i with
  | bvar | sort | const => rfl
  | app f a hf ha => simp [VExpr.instL,readsV,hf,ha]
  | lam d b hd hb | forallE d b hd hb =>
    simp [VExpr.instL,readsV,hd,hb]

/-- Actual source's n.is_closed metadata justifies using EnvId::EMPTY;
no variable can be read after independent universe substitution. -/
theorem closed_eval_equal (raw : RawExpr) (ps : List Nat) (e : VExpr)
    (us : List VLevel) (env : PartialEnv) (hr : toVExpr ps raw=some e)
    (closed : nativeRange (build (eraseMetadata raw))=0) :
    evalReadback [] (e.instL us)=evalReadback env (e.instL us) := by
  apply trim_closed
  intro i
  rw [reads_instL,←translated_reads _ _ _ hr]
  have h : mathematicalRange (eraseMetadata raw)=0 := by
    have hc := build_range_covers (eraseMetadata raw)
    rw [closed] at hc
    simpa [Covers,wordMax] using hc
  exact no_reads_when_zero _ h _

/-- Only valid expression and universe/ambient readback is admitted. Native
may bypass unnecessary ambient lookup for closed syntax; model deliberately
rejects missing readback rather than assume valid underlying memory. -/
def isBVar : RawExpr→Bool
  | .bvar _ => true
  | _ => false
def chooseKey (raw : RawExpr) (k : EvalKey) : EvalKey × Bool :=
  if isBVar raw then (k,true) else if nativeRange (build (eraseMetadata raw))=0 then (closeKey k,false) else (k,false)

def selectKey (db : EvalDb) (k : EvalKey) : Option (EvalKey × Bool) := do
  let (raw,ps) ← db.expr k.expr
  let _ ← toVExpr ps raw
  let _ ← db.sub k.sub
  let _ ← envFor db k.env
  pure (chooseKey raw k)

theorem close_key_semantic (db : EvalDb) (k : EvalKey) (raw : RawExpr) (ps : List Nat)
    (e : VExpr) (us : List VLevel) (env : PartialEnv)
    (hd : db.expr k.expr=some (raw,ps)) (ht : toVExpr ps raw=some e)
    (hs : db.sub k.sub=some us) (he : envFor db k.env=some env)
    (hc : nativeRange (build (eraseMetadata raw))=0) :
    evalExpected db (closeKey k)=evalExpected db k := by
  have hzero : envFor db 0=some [] := rfl
  simp [evalExpected,closeKey,hd,ht,hs,he,hzero]
  exact closed_eval_equal _ _ _ _ _ ht hc

theorem select_key_semantic (db : EvalDb) (k q : EvalKey) (bypass : Bool)
    (h : selectKey db k=some (q,bypass)) : evalExpected db q=evalExpected db k := by
  cases hd : db.expr k.expr with
  | none => simp [selectKey,hd] at h
  | some row =>
    obtain ⟨raw,ps⟩ := row
    cases ht : toVExpr ps raw with
    | none => simp [selectKey,hd,ht] at h
    | some e =>
      cases hs : db.sub k.sub with
      | none => simp [selectKey,hd,ht,hs] at h
      | some us =>
        cases he : envFor db k.env with
        | none => simp [selectKey,hd,ht,hs,he] at h
        | some env =>
          have hchoose : chooseKey raw k=(q,bypass) := by simpa [selectKey,hd,ht,hs,he] using h
          unfold chooseKey at hchoose
          split at hchoose
          · cases hchoose;rfl
          · split at hchoose
            · rename_i hc
              cases hchoose
              exact close_key_semantic _ _ _ _ _ _ _ hd ht hs he hc
            · cases hchoose;rfl
#print axioms reads_instL
#print axioms closed_eval_equal
#print axioms close_key_semantic
#print axioms select_key_semantic
end RustEval
