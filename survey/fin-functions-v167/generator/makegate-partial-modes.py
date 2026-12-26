from pathlib import Path
import json
names=json.loads(Path('partial-candidates.json').read_text());template=Path('GroupPartialFresh.lean').read_text('utf-8');header=template.split('run_cmd',1)[0];blocks=['run_cmd'+b for b in template.split('run_cmd')[1:]]
raw=['partialProd_succ','partialProd_init','partialSum_succ','partialSum_init'];norm=[n for n in names if n not in raw]
rawSrc=header
for n,b in zip(names,blocks):
 if n in raw:
  b=b.replace('  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"','  let checked := dst ++ `verifiedRaw\n  unless rawDeps.isEmpty do throwError "unexpected raw dependencies"\n  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})\n  unless (← collectAxioms checked).isEmpty do throwError "fresh actual raw theorem axioms"')
  rawSrc+=b
Path('GroupPartialRaw.lean').write_text(rawSrc,'utf-8');Path('GroupPartialNormalized.lean').write_text(header+''.join(b for n,b in zip(names,blocks) if n in norm),'utf-8');Path('partial-raw.json').write_text(json.dumps(raw),'utf-8');Path('partial-normalized.json').write_text(json.dumps(norm),'utf-8')