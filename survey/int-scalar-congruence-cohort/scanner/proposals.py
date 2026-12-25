import json,pathlib
w=pathlib.Path('int-scalar-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src.replace('.','_'),id=id,theorem=f'theorem {src.replace(chr(46),chr(95))} {ty} :=\n  {proof}',secondary=[]))
D='Replay_modeq_auto_0c884883ada34103.exportedNegative';DI='modeq_auto_0c884883ada34103'
M='Replay_modeq_auto_cf5130c66e05c95b.exportedNegative';MI='modeq_auto_cf5130c66e05c95b'
A='Replay_modeq_auto_89db5769f79d04b3.exportedNegative';AI='modeq_auto_89db5769f79d04b3'
S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';SI='divext_auto_8023228f2c6e6f69'
row('ofNat_dvd_natCast',DI,'{x y:Nat} : Int.ofNat x∣Int.ofNat y ↔ x∣y',f'dvdMagnitudeViaPA {D} (Int.ofNat x) (Int.ofNat y)')
row('natCast_dvd_ofNat',DI,'{x y:Nat} : Int.ofNat x∣Int.ofNat y ↔ x∣y',f'dvdMagnitudeViaPA {D} (Int.ofNat x) (Int.ofNat y)')
row('natCast_dvd',DI,'{n:Int} {m:Nat} : Int.ofNat m∣n↔m∣n.natAbs',f'dvdMagnitudeViaPA {D} (Int.ofNat m) n')
row('dvd_natCast',DI,'{m:Int} {n:Nat} : m∣Int.ofNat n↔m.natAbs∣n',f'dvdMagnitudeViaPA {D} m (Int.ofNat n)')
row('pow_right_injective',SI,'{a:Int} (h:1<a.natAbs) : Function.Injective (fun n:Nat=>Int.pow a n)',f'powInjectiveCF {S} h')
row('ModEq.listProd_one',MI,'{n:Int} {l:List Int} (h:∀ x∈l,Int.ModEq n x 1) : Int.ModEq n (intListProd l) 1',f'listProdOneCF {M} n l h')
row('ModEq.listSum_zero',AI,'{n:Int} {l:List Int} (h:∀ x∈l,Int.ModEq n x 0) : Int.ModEq n (intListSum l) 0',f'listSumZeroCF {A} n l h')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntScalarPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntScalarPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntScalarSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'ExtReplay_8023228f2c6e6f69' if id.startswith('divext') else 'ModeqReplay_'+id.split('_')[-1])+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntScalarPort\nopen Peanlib.IntScalar\n'+r['theorem']+'\nend Peanlib.IntScalarPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntScalarSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
