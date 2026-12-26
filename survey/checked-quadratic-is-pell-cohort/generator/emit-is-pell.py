from pathlib import Path
import json,sys
base=Path(__file__).parent;p=Path(sys.argv[1]);N=5;plan=json.loads((base/'is-pell-plan.json').read_text());forms=plan['claims']
src=(base/'emit-quad.py').read_text();exec(src[src.index('def variables'):src.index('for row in rows:')]);cert='  have C : Cert := by\n    refine ⟨?_,?_,?_,?_,?_⟩\n'
for i,(l,r) in enumerate(forms):
 vs=variables(r,variables(l,[]));args=' '.join(f'(encode {v}).{part}' for v in vs for part in ['pos','neg']);cert+='    · intro '+('x y' if i in [1,3] else 'd x y')+'\n';cert+=f'''      have E : Eqv {code(l)} {code(r)} := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative {projector(i,args)}
      exact {decode(l)}.symm.trans (((eqv_iff _ _).mp E).trans {decode(r)})
'''
A='{d:Int} {b:Zsqrtd d} : ';rows=[('isPell_norm',A+'isPellClean b ↔ qmul b (qstar b)=qone d','normProductCF C b'),('isPell_iff_mem_unitary',A+'isPellClean b ↔ qmul (qstar b) b=qone d ∧ qmul b (qstar b)=qone d','unitaryCF C b'),('isPell_star',A+'isPellClean b ↔ isPellClean (qstar b)','starCF C b')];result=[]
for a,ty,proof in rows:
 src='Pell.'+a;t='theorem '+a+' '+ty+' := by\n'+cert+'  exact '+proof+'\n';result.append(dict(source=src,alias=a,type=ty,theorem=t));(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport IsPellSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedIsPell\n'+t+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(p/'proposals.json').write_text(json.dumps(result,indent=2));(p/'RawTypeAudit.lean').write_text('import IsPellSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in result)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
