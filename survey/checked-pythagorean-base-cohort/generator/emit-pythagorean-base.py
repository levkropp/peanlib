from pathlib import Path
import json,sys
p=Path(sys.argv[1]); specs=[('',True),('a b c h',True),('a b c k h',True),('a b c k nz h',True),('a h',True),('a b h',False),('a b c h cp',False),('r h nz',True),('a h',False),('a h',False),('a h',False),('a b c r t h cp hr ht no1',False)]
def sel(i,body):
    if i==len(specs)-1:
        x='fun _ claim=>'+body
        for n in range(i-2,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    else:
        x='fun claim _=>'+body
        for n in range(i-1,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    return x
cert='  have C : PyCert := by\n    refine ⟨'+','.join('?_' for _ in specs)+'⟩\n'
for i,(args,stable) in enumerate(specs):
  if stable:
   if args:cert+=f'    · intro {args}\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n'
   else:cert+=f'    · apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no claim")})\n'
  else:cert+=f'    · intro {args}'+('' if i in [6,10] else ' no')+f'\n      '+('intro no\n      ' if i in [6] else '')+f'exact Replay.exportedNegative ({sel(i,"claim "+args+ (" no" if i!=10 else ""))})\n'
rows=[]
def add(src,typ,proof):
 alias=src.replace('.','_').replace("'",'prime')
 rows.append(dict(source=src,alias=alias,type=typ,theorem='theorem '+alias+' '+typ+' := by\n'+cert+'  '+proof+'\n'))
add('sq_ne_two_fin_zmod_four','(a:Fin 4) : fin4Square a ≠ (⟨2,by decide⟩:Fin 4)','exact fin4SqNeTwo C a')
add('Int.sq_ne_two_mod_four','(a:Int) : a*a%4≠2','exact sqNotTwoCF C a')
add('pythagoreanTriple_comm','{a b c:Int} : ZTriple a b c↔ZTriple b a c','exact ⟨commCF C,commCF C⟩')
add('PythagoreanTriple.zero',': ZTriple 0 0 0','exact zeroCF C')
add('PythagoreanTriple.eq','{a b c:Int} (h:ZTriple a b c) : a*a+b*b=c*c','exact commCF C (commCF C h)')
add('PythagoreanTriple.symm','{a b c:Int} (h:ZTriple a b c) : ZTriple b a c','exact commCF C h')
add('PythagoreanTriple.mul','{a b c:Int} (h:ZTriple a b c) (k:Int) : ZTriple (k*a) (k*b) (k*c)','exact scaleCF C h k')
add('PythagoreanTriple.mul_iff','{a b c:Int} (k:Int) (hk:k≠0) : ZTriple (k*a) (k*b) (k*c)↔ZTriple a b c','exact ⟨unscaleCF C k hk,fun h=>scaleCF C h k⟩')
add('PythagoreanTriple.even_odd_of_coprime','{a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : a%2=0∧b%2=1∨a%2=1∧b%2=0','exact primitiveParityCF C h hc')
add('PythagoreanTriple.ne_zero_of_coprime','{a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : c≠0','exact nonzeroCF C h hc')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.Compare Peanlib.PythagoreanPA\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport PythagoreanBaseSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PythagoreanBaseSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
