from pathlib import Path
import json,sys
p=Path(sys.argv[1]); specs=['a b e f h he hf','a b e f h hef','a e h','a b h','a b h','a b']
def sel(i,body):
 if i==len(specs)-1:
  x='fun _ claim=>'+body
  for n in range(i-2,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
 else:
  x='fun claim _=>'+body
  for n in range(i-1,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
 return x
cert='  have C : CmpCert := by\n    refine ⟨'+','.join('?_' for _ in specs)+'⟩\n'
for i,args in enumerate(specs):
 cert+=f'    · intro {args} no\n      exact Replay.exportedNegative ({sel(i,"claim "+args+" no")})\n'
rows=[]
def add(src,typ,proof):
 alias=src.replace('.','_').replace("'",'prime')
 rows.append(dict(source=src,alias=alias,type=typ,theorem='theorem '+alias+' '+typ+' := by\n'+cert+'  '+proof+'\n'))
for typ,pre in [('PosNum','p'),('Num','n')]:
 add(typ+'.cmp_to_nat',f'(a b:{typ}) : {pre}Sound a b',f'exact {pre}Cmp C a b')
 add(typ+'.lt_to_nat',f'{{a b:{typ}}} : {pre}Val a<{pre}Val b↔{pre}Lt a b',f'exact {pre}LtCF C a b')
 add(typ+'.le_to_nat',f'{{a b:{typ}}} : {pre}Val a≤{pre}Val b↔{pre}Le a b',f'exact {pre}LeCF C a b')
 add(typ+'.cmp_swap',f'(a b:{typ}) : ({pre}CmpClean a b).swap={pre}CmpClean b a',f'exact {pre}SwapCF C a b')
 add(typ+'.cmp_eq',f'(a b:{typ}) : {pre}CmpClean a b=.eq↔a=b',f'exact {pre}EqCF C a b')
 add(typ+'.le_iff_cmp',f'{{a b:{typ}}} : {pre}Le a b↔{pre}CmpClean a b≠.gt',f'exact {pre}LeCmpCF C a b')
add('ZNum.cmp_to_int','(a b:ZNum) : zSound a b','exact zCmp C a b')
add('ZNum.lt_to_int','{a b:ZNum} : zInt a<zInt b↔zLt a b','exact zLtCF C a b')
add('ZNum.le_to_int','{a b:ZNum} : zInt a≤zInt b↔zLe a b','exact zLeCF C a b')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.BinaryNat Peanlib.CheckedBinaryCompare Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport BinaryCompareSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import BinaryCompareSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
