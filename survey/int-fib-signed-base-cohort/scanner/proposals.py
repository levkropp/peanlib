import json,pathlib
w=pathlib.Path('int-fib-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntFibReplay_'
def pin(n):return r+n+'.exportedNegative'
row('fib_natCast','fib_total','(n:Nat) : iFib (n:Int)=(fibNat n:Int)',f'iFibOfNatCF {pin("fib_total")} n')
row('fib_zero','fib_start_zero',': iFib 0=0',f'iFibZeroCF {pin("fib_start_zero")}')
row('fib_one','fib_start_one',': iFib 1=1',f'iFibOneCF {pin("fib_start_one")}')
row('fib_two','nat_fib_two',': iFib 2=1',f'iFibTwoCF {pin("nat_fib_two")}')
row('fib_neg_one','fib_start_one',': iFib (-1)=1',f'iFibNegOneCF {pin("fib_start_one")}')
row('fib_neg_two','nat_fib_two',': iFib (-2)=-1',f'iFibNegTwoCF {pin("nat_fib_two")}')
row('fib_of_nonneg','fib_total','{n:Int} (hn:0≤n) : iFib n=(fibNat n.toNat:Int)',f'iFibNonnegCF {pin("fib_total")} hn')
row('fib_of_odd','fib_total','{n:Int} (hn:iOdd n) : iFib n=(fibNat n.natAbs:Int)',f'iFibOddCF {pin("fib_total")} hn')
row('fib_two_mul_add_one_eq_natFib_natAbs','fib_total','{n:Int} : iFib (2*n+1)=(fibNat (2*n+1).natAbs:Int)',f'iFibOddCF {pin("fib_total")} ⟨n,rfl⟩')
row('fib_two_mul_add_one_pos','fib_positive','{n:Int} : 0<iFib (2*n+1)',f'iFibOddPosCF {pin("fib_positive")} _ ⟨n,rfl⟩')
row('fib_eq_zero','fib_positive','{n:Int} : iFib n=0↔n=0',f'iFibEqZeroCF {pin("fib_positive")} n')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntFibPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntFibPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntFibPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntFibSupport\nimport IntFibReplay_'+id+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntFibPort\nopen Peanlib.IntFib Peanlib.ENatPowCompare\n'+r['theorem']+'\nend Peanlib.IntFibPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntFibSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
