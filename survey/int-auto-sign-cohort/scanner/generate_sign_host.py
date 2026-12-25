#!/usr/bin/env python3
from pathlib import Path
import json
w=Path('signed-auto/sign-cases')
rows=json.loads((w/'proposals.json').read_text())
host=Path('signed-auto/host');host.mkdir(exist_ok=True)
base=next(Path('int-tranche/replays').glob('*.lean')).read_text().split('\nnamespace Replay\n')[0]
extended=Path('int-tranche-two/raw-replays/int_two_square_eq_iff.lean').read_text().split('\nnamespace Replay\n')[0]
for row in rows:
 id=row['id'];alias=row['alias'];source=row['source'];suffix=id.removeprefix('signed_auto_')
 f=w/'raw-replays'/(id+'.lean')
 if not f.exists():continue
 data=f.read_text()
 if '\nnamespace Replay\n' not in data or not data.endswith('\nend Replay\n'):continue
 i=data.index('\nnamespace Replay\n');assert data[:i] in (base,extended)
 name='Replay_'+id;module='AutoReplay_'+suffix;port='AutoPort_'+suffix;fresh='AutoFresh_'+suffix
 body=data[i:].replace('\nnamespace Replay\n','\nnamespace '+name+'\n').replace('\nend Replay\n','\nend '+name+'\n')
 (host/(module+'.lean')).write_text('import IntMoreReplays\n'+body)
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{source}
  let t ← getConstInfo ``Peanlib.SignedEncoding.{alias}
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.{alias}
  unless ax.isEmpty do throwError "Axioms in exact port: {{ax}}"
  logInfo "exact zero-axiom: {source}"
'''
 (host/(port+'.lean')).write_text('import Mathlib.Algebra.Group.Int.Units\nimport Mathlib.Data.Int.Order.Basic\nimport IntAutoSemantic\nimport '+module+'\nimport Lean.Util.CollectAxioms\n\nnamespace Peanlib.SignedEncoding\n'+row['theorem']+'\nend Peanlib.SignedEncoding\n'+checks)
 (host/(fresh+'.lean')).write_text('import '+port+'\n'+checks)
 print(suffix)

