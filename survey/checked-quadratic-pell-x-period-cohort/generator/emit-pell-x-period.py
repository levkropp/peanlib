from pathlib import Path
import json,sys
p=Path(sys.argv[1]);N=6
def pr(idx,args,i=0):
 if i==N-2:return f'(fun f{i} t{i} => '+(f'f{i}' if idx==i else f't{i}')+' '+args+' no)'
 if i==idx:return f'(fun f{i} _ => f{i} '+args+' no)'
 return f'(fun _ t{i} => t{i} '+pr(idx,args,i+1)+')'
args=['a d n','a d n j x y u v prm h0 h1','a d n j x y u v z w prm h0 h1 h2','a d n j k x y u v z w prm hk h0 h1 h2','a d n j x y u v z w prm h0 h1 h2','a d n j k r x y u v z w prm hk hr h0 h1 h2'];cert='  have C : PeriodCert := by\n    refine ⟨?_,?_,?_,?_,?_,?_⟩\n'+''.join('    · intro '+a+' no\n      exact Replay.exportedNegative '+pr(i,a)+'\n' for i,a in enumerate(args));rows=[];A='{a:Nat} (a1:1<a) '
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('xn_modEq_x2n_add_lem',A+'(n j:Nat) : xnClean a a1 n ∣ (a*a-1)*ynClean a a1 n*(ynClean a a1 n*xnClean a a1 j)+xnClean a a1 j','  exact dvdLemCF C a a1 n j')
add('xn_modEq_x2n_add',A+'(n j:Nat) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n+j)+xnClean a a1 j) 0','  exact add2CF C a a1 n j')
add('xn_modEq_x2n_sub_lem',A+'{n j:Nat} (h:j≤n) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n-j)+xnClean a a1 j) 0','  exact sub2LemCF C a a1 h')
add('xn_modEq_x2n_sub',A+'{n j:Nat} (h:j≤2*n) : sameMod (xnClean a a1 n) (xnClean a a1 (2*n-j)+xnClean a a1 j) 0','  exact sub2CF C a a1 h')
add('xn_modEq_x4n_add',A+'(n j:Nat) : sameMod (xnClean a a1 n) (xnClean a a1 (4*n+j)) (xnClean a a1 j)','  exact add4CF C a a1 n j')
add('xn_modEq_x4n_sub',A+'{n j:Nat} (h:j≤2*n) : sameMod (xnClean a a1 n) (xnClean a a1 (4*n-j)) (xnClean a a1 j)','  exact sub4CF C a a1 h')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellPeriodSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPeriod Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellPeriodSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
