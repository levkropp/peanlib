#!/usr/bin/env python3
from pathlib import Path
import json
w=Path('znum-next/auto');rows=json.loads((w/'proposals.json').read_text())
host=Path('znum-next/host')
base=next(Path('int-tranche/replays').glob('*.lean')).read_text().split('\nnamespace Replay\n')[0]
extended=Path('int-tranche-two/raw-replays/int_two_square_eq_iff.lean').read_text().split('\nnamespace Replay\n')[0]
parts=[]
for id in sorted({r['id'] for r in rows}):
 f=w/'raw-replays'/(id+'.lean');data=f.read_text();i=data.index('\nnamespace Replay\n');assert data[:i] in (base,extended) and data.endswith('\nend Replay\n')
 name='Replay_'+id;parts.append(data[i:].replace('\nnamespace Replay\n','\nnamespace '+name+'\n').replace('\nend Replay\n','\nend '+name+'\n'))
(host/'ZBinaryAutoReplays.lean').write_text('import IntMoreReplays\n'+'\n'.join(parts))
proofs='import ZBinarySemantic\nimport ZBinaryAutoReplays\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.BinaryNat\nopen Peanlib.SignedEncoding\n'+'\n\n'.join(r['theorem'] for r in rows)+'\nend Peanlib.BinaryNat\n'
checks='\nopen Lean Meta Elab Command in\nrun_cmd liftTermElabM do\n'
for r in rows:
 checks+=f'  let s ← getConstInfo ``{r["source"]}\n  let t ← getConstInfo ``Peanlib.BinaryNat.{r["alias"]}\n  unless ← isDefEq s.type t.type do throwError "Type mismatch: {r["source"]}"\n  let ax ← collectAxioms ``Peanlib.BinaryNat.{r["alias"]}\n  unless ax.isEmpty do throwError "Axioms in {r["source"]}: {{ax}}"\n  logInfo "exact zero-axiom: {r["source"]}"\n'
(host/'ZBinaryAutoPorts.lean').write_text(proofs+checks)
(host/'ZBinaryAutoFreshImport.lean').write_text('import ZBinaryAutoPorts\n'+checks)

