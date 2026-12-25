import json,pathlib
w=pathlib.Path('int-fib-recurrence');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntFibReplay_'
def pin(n):return r+n+'.exportedNegative'
row('fib_neg','fib_total','(n:Int) : iFib (-n)=negCFIte n',f'signedNegCF {pin("fib_total")} n')
row('fib_neg_natCast','fib_total','(n:Nat) : iFib (-(n:Int))=Int.pow (-1) (n+1)*(fibNat n:Int)',f'fibNegNatPowCF {pin("fib_total")} n')
row('fib_add_two','fib_at_step','(n:Int) : iFib (n+2)=iFib n+iFib (n+1)',f'fibStepSignedCF {pin("fib_at_step")} n')
row('fib_eq_fib_add_two_sub_fib_add_one','fib_at_step','(n:Int) : iFib n=iFib (n+2)-iFib (n+1)',f'fibStepSubRightCF {pin("fib_at_step")} n')
row('fib_add_one','fib_at_step','(n:Int) : iFib (n+1)=iFib (n+2)-iFib n',f'fibStepSubLeftCF {pin("fib_at_step")} n')
row('gcd_fib','nat_fib_gcd','(m n:Int) : Int.gcd (iFib m) (iFib n)=fibNat (Int.gcd m n)',f'fibGcdSignedCF {pin("nat_fib_gcd")} m n')
row('fib_dvd','nat_fib_gcd','(m n:Int) (h:m∣n) : iFib m∣iFib n',f'fibDvdSignedCF {pin("nat_fib_gcd")} m n h')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntFibRecPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntFibRecPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntFibRecPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntFibRecSupport\nimport IntFibReplay_'+id+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntFibRecPort\nopen Peanlib.IntFib Peanlib.IntFibRec Peanlib.ENatPowCompare\n'+r['theorem']+'\nend Peanlib.IntFibRecPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntFibRecSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
