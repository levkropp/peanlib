import json,pathlib
w=pathlib.Path('int-interval-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntIntervalReplay_'
def pin(n):return r+n+'.exportedNegative'
id='scope_list_sum_const';H='IntIntervalReplay_scope_list_sum_const.exportedNegative'
for src,op,expr in [('card_Icc','cardIcc','(b+1-a).toNat'),('card_Ico','cardIco','(b-a).toNat'),('card_Ioc','cardIoc','(b-a).toNat'),('card_Ioo','cardIoo','(b-a-1).toNat'),('card_uIcc','cardUIcc','(b-a).natAbs+1')]:
 row(src,id,f'(a b:Int) : {op} a b={expr}',f'{op}CF {H} a b')
for src,op,cond,expr in [('card_Icc_of_le','cardIcc','a≤b+1','b+1-a'),('card_Ico_of_le','cardIco','a≤b','b-a'),('card_Ioc_of_le','cardIoc','a≤b','b-a'),('card_Ioo_of_lt','cardIoo','a<b','b-a-1')]:
 row(src,id,f'(a b:Int) (h:{cond}) : Int.ofNat ({op} a b)={expr}',f'{op}'+('LtCF' if op=='cardIoo' else 'LeCF')+f' {H} a b h')
for src,op,cond,expr in [('card_fintype_Icc_of_le','fcardIcc','a≤b+1','b+1-a'),('card_fintype_Ico_of_le','fcardIco','a≤b','b-a'),('card_fintype_Ioc_of_le','fcardIoc','a≤b','b-a'),('card_fintype_Ioo_of_lt','fcardIoo','a<b','b-a-1')]:
 row(src,id,f'(a b:Int) (h:{cond}) : Int.ofNat ({op} a b)={expr}',f'{op}CF {H} a b h')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntIntervalPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntIntervalPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntIntervalSupport\nimport IntIntervalReplay_'+id+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntIntervalPort\nopen Peanlib.IntInterval\n'+r['theorem']+'\nend Peanlib.IntIntervalPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntIntervalSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
