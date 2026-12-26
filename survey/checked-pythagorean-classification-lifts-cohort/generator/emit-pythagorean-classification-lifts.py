from pathlib import Path
import json,sys
p=Path(sys.argv[1]); specs=[('',True),('a b c h',True),('a b c k h',True),('a b c k nz h',True),('a h',True),('a b h',False),('a b c h cp',False),('r h nz',True),('a h',False),('a h',False),('a h',False),('a b c r t h cp hr ht no1',False)]
specs += [('d a h',False),('d a h',False),('a b c g h gh',False),('a b c h cp d da db',True),('ap an bp bn cp cn',True),('ap an',True),('a',False)]
def sel(i,body):
    if i==len(specs)-1:
        x='fun _ claim=>'+body
        for n in range(i-2,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    else:
        x='fun claim _=>'+body
        for n in range(i-1,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    return x
cert='  have B : PyCert := by\n    refine ⟨'+','.join('?_' for _ in specs[:12])+'⟩\n'
for i,(args,stable) in enumerate(specs):
  if i==12:cert+='  have D : DivCert := by\n    refine ⟨B,'+','.join('?_' for _ in specs[12:16])+'⟩\n'
  if i==16:cert+='  have C : ClassCert := by\n    refine ⟨D,'+','.join('?_' for _ in specs[16:])+'⟩\n'
  if stable:
   if i in [16,17]:cert+=f'    · intro {args}\n      unfold Eqv\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n';continue
   if args:cert+=f'    · intro {args}\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n'
   else:cert+=f'    · apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no claim")})\n'
  else:cert+=f'    · intro {args}'+('' if i in [6,10] else ' no')+f'\n      '+('intro no\n      ' if i in [6] else '')+f'exact Replay.exportedNegative ({sel(i,"claim "+args+ (" no" if i!=10 else ""))})\n'
rows=[]
def add(src,typ,proof):
 alias=src.replace('.','_').replace("'",'prime')
 rows.append(dict(source=src,alias=alias,type=typ,theorem='theorem '+alias+' '+typ+' := by\n'+cert+'  '+proof+'\n'))
add('PythagoreanTriple.gcd_dvd','{a b c:Int} (h:ZTriple a b c) : Int.ofNat (Int.gcd a b)∣c','exact gcdDvdCF D h')
add('PythagoreanTriple.normalize','{a b c:Int} (h:ZTriple a b c) : ZTriple (a/Int.ofNat (Int.gcd a b)) (b/Int.ofNat (Int.gcd a b)) (c/Int.ofNat (Int.gcd a b))','exact normalizeCF D h')
add('PythagoreanTriple.coprime_of_coprime','{a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : Int.gcd b c=1','exact coprimeOtherCF D h hc')
add('PythagoreanTriple.mul_isClassified','{a b c:Int} (h:ZTriple a b c) (k:Int) (hc:Classified a b) : Classified (k*a) (k*b)','exact mulClassCF C k hc')
add('PythagoreanTriple.isClassified_of_isPrimitiveClassified','{a b c:Int} (h:ZTriple a b c) (hp:Primitive a b) : Classified a b','exact primitiveToClassCF C hp')
add('PythagoreanTriple.isClassified_of_normalize_isPrimitiveClassified','{a b c:Int} (h:ZTriple a b c) (hc:Primitive (a/Int.ofNat (Int.gcd a b)) (b/Int.ofNat (Int.gcd a b))) : Classified a b','exact normPrimitiveToClassCF C hc')
add('PythagoreanTriple.isPrimitiveClassified_of_coprime_of_zero_left','{a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (ha:a=0) : Primitive a b','exact primitiveZeroLeftCF C hc ha')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport PythagoreanClassSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PythagoreanClassSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
