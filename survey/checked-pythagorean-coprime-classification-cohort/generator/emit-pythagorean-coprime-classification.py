from pathlib import Path
import json,sys
p=Path(sys.argv[1]); specs=[('',True),('a b c h',True),('a b c k h',True),('a b c k nz h',True),('a h',True),('a b h',False),('a b c h cp',False),('r h nz',True),('a h',False),('a h',False),('a h',False),('a b c r t h cp hr ht no1',False)]
specs += [('d a h',False),('d a h',False),('a b c g h gh',False),('a b c h cp d da db',True),('ap an bp bn cp cn',True),('ap an',True),('a',False)]
specs += [('a b z cp h',False),('a r h',False),('a b c r h ha hb hc',True),('a b c h hc ha hb',False),('m n b r t h hb hm hn no1',False),('a b g x y gh nz hx hy d dx dy',True)]
specs += [('a b d h',True),('a b',True),('ap an bp bn',True),('a b h',True)]
specs += [('m n d r t h hm hn diff div',False),('m n r t hm hn h div',False),('m n d r t cp h hm hn diff D dm dn',True),('m n d r t cp h hm hn s D dm dn',True)]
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
  if i==16:cert+='  have K : ClassCert := by\n    refine ⟨D,'+','.join('?_' for _ in specs[16:19])+'⟩\n'
  if i==19:cert+='  have P : ParamCert := by\n    refine ⟨K,'+','.join('?_' for _ in specs[19:25])+'⟩\n'
  if i==25:cert+='  have G : GeneralCert := by\n    refine ⟨P,'+','.join('?_' for _ in specs[25:29])+'⟩\n'
  if i==29:cert+='  have C : CoprimeCert := by\n    refine ⟨G,'+','.join('?_' for _ in specs[29:])+'⟩\n'
  if stable:
   if i in [16,17,27]:cert+=f'    · intro {args}\n      unfold Eqv\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n';continue
   if args:cert+=f'    · intro {args}\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n'
   else:cert+=f'    · apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no claim")})\n'
  else:cert+=f'    · intro {args}'+('' if i in [6,10,29,30] else ' no')+f'\n      '+('intro no\n      ' if i in [6] else '')+f'exact Replay.exportedNegative ({sel(i,"claim "+args+ (" no" if i not in [10,29,30] else ""))})\n'
rows=[]
def nameExpr(s):
 if s.startswith('_private.'):
  pref,ix,tail=s.rsplit('.',2)
  return f'(Name.str (Name.num `{pref} {ix}) "{tail}")'
 return '`'+s
def add(src,typ,proof):
 alias=src.replace('.','_').replace("'",'prime')
 rows.append(dict(source=src,alias=alias,type=typ,theorem='theorem '+alias+' '+typ+' := by\n'+cert+'  '+proof+'\n'))
priv='_private.Mathlib.NumberTheory.PythagoreanTriples.0.'
for parity,hm,hn,branch in [('even_odd',0,1,'Or.inl'),('odd_even',1,0,'Or.inr')]:
 add(priv+'coprime_sq_sub_sq_add_of_'+parity,f'{{m n:Int}} (h:Int.gcd m n=1) (hm:m%2={hm}) (hn:n%2={hn}) : Int.gcd (sqPow m-sqPow n) (sqPow m+sqPow n)=1',f'exact coprimeDiffSumCF C m n h ({branch} ⟨hm,hn⟩)')
 add(priv+'coprime_sq_sub_mul_of_'+parity,f'{{m n:Int}} (h:Int.gcd m n=1) (hm:m%2={hm}) (hn:n%2={hn}) : Int.gcd (sqPow m-sqPow n) (2*m*n)=1',f'exact coprimeDiffProdCF C m n h ({branch} ⟨hm,hn⟩)')
add(priv+'coprime_sq_sub_mul','{m n:Int} (h:Int.gcd m n=1) (hp:OppParity m n) : Int.gcd (sqPow m-sqPow n) (2*m*n)=1','exact coprimeDiffProdCF C m n h hp')
add('PythagoreanTriple.coprime_classification','{a b c:Int} : ZTriple a b c∧Int.gcd a b=1↔FullPrimitive a b c','exact fullCoprimeCF C a b c')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo {nameExpr(s)}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport PythagoreanCoprimeSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PythagoreanCoprimeSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join(nameExpr(r['source']) for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
