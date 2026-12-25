from pathlib import Path
import json,sys
base=Path(__file__).parent;p=Path(sys.argv[1]);N=7
src=(base/'emit-quad.py').read_text();exec(src[src.index('def variables'):src.index('for row in rows:')]);
v=lambda x:['v',x];c=lambda n:['c',n];add=lambda a,b:['add',a,b];sub=lambda a,b:['sub',a,b];mul=lambda a,b:['mul',a,b];neg=lambda a:['neg',a];sq=lambda a:mul(a,a);d,x,y=map(v,['d','x','y']); X=sq(x);Y=mul(d,sq(y));Norm=sub(X,Y); forms=[(add(X,mul(mul(d,y),neg(y))),Norm),(add(mul(x,neg(y)),mul(y,x)),c(0)),(add(X,mul(mul(d,neg(y)),y)),Norm),(add(mul(x,y),mul(neg(y),x)),c(0)),(X,add(c(1),Y)),(Y,sub(X,c(1)))]
def pr(index,args,j=0):
 if j==N-2:return f'(fun f{j} t{j} => no ('+(f'f{j}' if index==j else f't{j}')+' '+args+'))'
 if j==index:return f'(fun f{j} _ => no (f{j} '+args+'))'
 return f'(fun _ t{j} => t{j} '+pr(index,args,j+1)+')'
cert='  have C : Cert := by\n    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩\n'
for i,(l,r) in enumerate(forms):
 args=' '.join(f'(encode {v}).{p}' for v in (['x','y'] if i in [1,3] else ['d','x','y']) for p in ['pos','neg']);cert+='    · intro d x y'+(' hp' if i>=4 else '')+'\n'
 if i>=4:cert+=f'      have HP : Eqv {code(Norm)} (natCode 1) := (eqBridge _ _ {decode(Norm)} (natCode_correct 1)).mpr hp\n';args+=' HP'
 cert+=f'''      have E : Eqv {code(l)} {code(r)} := by
        unfold Eqv
        apply Decidable.byContradiction
        intro no
        exact Replay.exportedNegative {pr(i,args)}
      exact {decode(l)}.symm.trans (((eqv_iff _ _).mp E).trans {decode(r)})
'''
cert+='    · intro n\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative '+pr(6,'n')+'\n'
bind='{d:Int} (a:Sol d) : ';rows=[('Pell.Solution₁.prop','prop',bind+'Int.pow (sx a) 2-d*Int.pow (sy a) 2=1','propFull C a'),('Pell.Solution₁.prop_x','prop_x',bind+'Int.pow (sx a) 2=1+d*Int.pow (sy a) 2','propXFull C a'),('Pell.Solution₁.prop_y','prop_y',bind+'d*Int.pow (sy a) 2=Int.pow (sx a) 2-1','propYFull C a'),('Pell.is_pell_solution_iff_mem_unitary','is_pell_solution_iff_mem_unitary','{d:Int} {a:Zsqrtd d} : Int.pow a.re 2-d*Int.pow a.im 2=1 ↔ qmul (qstar a) a=qone d ∧ qmul a (qstar a)=qone d','unitaryFull C a')];result=[]
for src,a,ty,proof in rows:
 t='theorem '+a+' '+ty+' := by\n'+cert+'  exact '+proof+'\n';result.append(dict(source=src,alias=a,type=ty,theorem=t));(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellPropertySupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.CheckedPellProperty\n'+t+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(p/'proposals.json').write_text(json.dumps(result,indent=2));(p/'RawTypeAudit.lean').write_text('import PellPropertySupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in result)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
