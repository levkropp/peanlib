import json,pathlib
w=pathlib.Path('int-range-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntIntervalReplay_'
def pin(n):return r+n+'.exportedNegative'
id='scope_list_sum_const';H='IntIntervalReplay_scope_list_sum_const.exportedNegative'
row('mem_range_iff',id,'{m n r:Int} : r∈intervalList m (n-m).toNat↔m≤r∧r<n',f'memRangeSignedCF {H}')
row('natCast_covBy',id,'{a b:Nat} : (Int.ofNat a<Int.ofNat b∧∀ c:Int,Int.ofNat a<c→¬c<Int.ofNat b)↔(a<b∧∀ c:Nat,a<c→¬c<b)',f'castCovByCF {H}')
row('strictMonoOn_natAbs',id,': ∀ {a:Int},0≤a→∀ {b:Int},0≤b→a<b→a.natAbs<b.natAbs',f'fun {{a}} ha {{b}} hb hab=>absStrictMonoCF {H} ha hb hab')
row('strictAntiOn_natAbs',id,': ∀ {a:Int},a≤0→∀ {b:Int},b≤0→a<b→b.natAbs<a.natAbs',f'fun {{a}} ha {{b}} hb hab=>absStrictAntiCF {H} ha hb hab')
row('injOn_natAbs_Ici',id,': ∀ {a:Int},0≤a→∀ {b:Int},0≤b→a.natAbs=b.natAbs→a=b',f'fun {{a}} ha {{b}} hb h=>absInjNonnegCF {H} ha hb h')
row('injOn_natAbs_Iic',id,': ∀ {a:Int},a≤0→∀ {b:Int},b≤0→a.natAbs=b.natAbs→a=b',f'fun {{a}} ha {{b}} hb h=>absInjNonposCF {H} ha hb h')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntRangePort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntRangePort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntRangePort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntRangeSupport\nimport IntIntervalReplay_'+id+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntRangePort\nopen Peanlib.IntInterval Peanlib.IntRange\n'+r['theorem']+'\nend Peanlib.IntRangePort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntRangeSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
