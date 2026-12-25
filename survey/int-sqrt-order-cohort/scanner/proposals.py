import json,pathlib
w=pathlib.Path('int-sqrt-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntSqrtReplay_'
def pin(n):return r+n+'.exportedNegative'
row('sqrt_eq','nat_sqrt_eq','(n:Int) : iRoot (n*n)=Int.ofNat n.natAbs',f'iRootSquareCF {pin("nat_sqrt_eq")} n')
row('exists_mul_self','nat_sqrt_eq','(x:Int) : (∃ n:Int,n*n=x)↔iRoot x*iRoot x=x',f'iRootExistsSquareCF {pin("nat_sqrt_eq")} x')
row('sqrt_nonneg','sqrt_total','(n:Int) : 0≤iRoot n',f'iRootNonnegCF {pin("sqrt_total")} n')
row('sqrt_natCast','sqrt_total','(n:Nat) : iRoot (n:Int)=(n.sqrt:Int)',f'iRootNatCF {pin("sqrt_total")} n')
row('sqrt_ofNat','sqrt_total','(n:Nat) : iRoot (Int.ofNat n)=Int.ofNat n.sqrt',f'iRootNatCF {pin("sqrt_total")} n')
row('abs_le_sqrt','nat_le_sqrt','{a b:Int} (h:0≤b) : iAbs a≤iRoot b↔a*a≤b',f'iAbsRootCF {pin("nat_le_sqrt")} h')
row('abs_le_sqrt_iff_sq_le','nat_le_sqrt','{a b:Int} (h:0≤b) : iAbs a≤iRoot b↔Int.pow a 2≤b',f'iAbsRootPowCF {pin("nat_le_sqrt")} h')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntSqrtPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntSqrtPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntSqrtSupport\nimport IntSqrtReplay_'+id+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntSqrtPort\nopen Peanlib.IntSqrt Peanlib.ENatPowCompare\n'+r['theorem']+'\nend Peanlib.IntSqrtPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntSqrtSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
