from pathlib import Path
import json,sys
base=Path(__file__).parent
mode=sys.argv[1]
work=Path(sys.argv[2])
pick=sys.argv[3] if len(sys.argv)>3 else None
if mode=='pred':
 rows=json.loads((base/'cases.json').read_text())
 root='Replay.exportedNegative'
else:
 refs=json.loads((base.parent/'cloud-fin-castpred-order-plan/pinned-reuse.json').read_text())
 rows=[r for r in refs if (mode=='strict' and r['native']=='StrictPort.lean') or (mode=='weak' and r['native']=='MonoPort.lean')]
 root='Replay.arithmetic'
assert rows,mode
raw='''import Mathlib.Order.Fin.Basic
import Lean.Util.CollectAxioms
open Lean Elab Command
'''
for r in rows:
 raw+=f"""run_cmd liftTermElabM do
  let env ← getEnv
  let source := `{r['source']}
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
"""
(work/'RawTypeAudit.lean').write_text(raw)
if not (work/'RawTypeAudit.log').exists():sys.exit()
deps=dict(json.loads(s) for s in (work/'RawTypeAudit.log').read_text().splitlines() if s.startswith('["'))
assert len(deps)==len(rows),deps
if pick:
 rows=[r for r in rows if r['source']==pick]
 assert len(rows)==1,pick
head='''import GroupedPort
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
'''
for m in ['Raw','Normalized']:
 out=head
 for r in rows:
  src,proof=r['source'],r['theorem'];ds=deps[src]
  if bool(ds)!=(m=='Normalized'):continue
  checked='Peanlib.FinPredFresh.'+src.replace('.','_')
  out+=f"""
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `{src}
  let proof := `{proof}
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive original source proof used"
  unless sourceOccurs env `{root} clean.value.getUsedConstants.toList do throwError "PA interpretation root absent"
  unless sourceOccurs env `Replay.verified clean.value.getUsedConstants.toList do throwError "PA verified root absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #[{','.join(json.dumps(d) for d in ds)}] do throwError "actual source dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {{}} raw.type cleanType | throwError "kernel rejected full original type"
"""
  if m=='Raw':
   out+=f"""  let checked := `{checked}
  addDecl (.thmDecl {{name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr}})
  unless (← collectAxioms checked).isEmpty do throwError "fresh theorem has axioms"
"""
  else:
   out+="""  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh typed assignment rejected"
"""
  out+=f"""  IO.println (toJson rawDeps).compress
#print axioms {proof}
"""
 (work/f'GroupedFresh{m}.lean').write_text(out)
