/-
  Optional inventory audit. It only examines elaborated types, plus bodies of
  proposition-valued definitions (never theorem proofs). Its tags are syntax
  evidence for routing a declaration to an encoding review, not a test of PA
  expressibility, equivalence, or provability. The output is not trusted by
  Peanis and makes no changes to certificates or the coverage ledger.
-/
import Mathlib

open Lean Elab Command
namespace Peanlib.ScopeAudit

structure Footprint where
  constants : Std.HashSet String := {}
  domains : Std.HashSet String := {}
  deriving Inhabited

private def head (e : Expr) : String :=
  match e.consumeMData with
  | .sort .zero => "Prop"
  | .sort _ => "Type"
  | .forallE .. => "function"
  | .bvar _ => "bound-variable"
  | .fvar _ => "free-variable"
  | e => match e.getAppFn with
    | .const n _ => n.toString
    | _ => "other"

private partial def walk (e : Expr) (s : Footprint) : Footprint :=
  match e with
  | .const n _ => { s with constants := s.constants.insert n.toString }
  | .app f a => walk a (walk f s)
  | .forallE _ d b _ =>
    walk b (walk d { s with domains := s.domains.insert (head d) })
  | .lam _ d b _ =>
    walk b (walk d { s with domains := s.domains.insert (head d) })
  | .letE _ t v b _ => walk b (walk v (walk t s))
  | .mdata _ b => walk b s
  | .proj n _ b => walk b { s with constants := s.constants.insert n.toString }
  | _ => s

private partial def propValued : Expr → Bool
  | .forallE _ _ b _ => propValued b
  | .mdata _ b => propValued b
  | .sort .zero => true
  | _ => false

private def sorted (xs : Std.HashSet String) : Array String :=
  xs.toArray.qsort (· < ·)

private def footprint (e : Expr) : Json :=
  let s := walk e {}
  toJson (sorted s.domains, sorted s.constants)

set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".work/scope-footprints.ndjson" .write
  let mut count := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless Name.isPrefixOf `Mathlib mod.module do continue
    let mut rows : Array Json := #[]
    for d in data.constants do
      let name := d.name.toString
      let row ← match d with
        | .thmInfo t => pure (Json.arr #[.str name, .str "theorem", footprint t.type])
        | .defnInfo t =>
          if propValued t.type then
            pure (Json.arr #[.str name, .str "prop-definition", footprint t.type, footprint t.value])
          else pure (Json.arr #[.str name, .str "definition", footprint t.type])
        | _ => pure (Json.arr #[.str name, .str "other", footprint d.type])
      rows := rows.push row
    out.putStrLn (Json.arr #[.str mod.module.toString, .arr rows]).compress
    count := count + 1
  out.flush
  IO.println s!"Scope footprint audit read {count} Mathlib modules."

end Peanlib.ScopeAudit