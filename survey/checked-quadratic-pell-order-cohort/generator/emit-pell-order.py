from pathlib import Path
import sys,json
p=Path(sys.argv[1]);A='{a:Nat} (a1:1<a)';N=5
def pr(idx,args,i=0):
 if i==N-2:return f'(fun f{i} t{i} => '+(f'f{i}' if idx==i else f't{i}')+' '+args+' no)'
 if i==idx:return f'(fun f{i} _ => f{i} '+args+' no)'
 return f'(fun _ t{i} => t{i} '+pr(idx,args,i+1)+')'
forms=['a d n','a d a1 n x y p','a d a1 n x y p','a d a1 n x y p','a d a1 n m x y z w mn p q'];cert='  have C : OrderCert := by\n    refine ⟨?_,?_,?_,?_,?_⟩\n'+''.join('    · intro '+args+' no\n      exact Replay.exportedNegative '+pr(i,args)+'\n' for i,args in enumerate(forms));rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('x_pos',A+' (n:Nat) : 0<xnClean a a1 n','  exact xposCF C a a1 n')
add('n_lt_xn',A+' (n:Nat) : n<xnClean a a1 n','  exact xgtCF C a a1 n')
add('yn_ge_n',A+' (n:Nat) : n≤ynClean a a1 n','  exact ygeCF C a a1 n')
add('strictMono_x',A+' : ∀ {m n:Nat}, m<n→xnClean a a1 m<xnClean a a1 n','  intro m n mn\n  exact (monoCF C a a1 mn).1')
add('strictMono_y',A+' : ∀ {m n:Nat}, m<n→ynClean a a1 m<ynClean a a1 n','  intro m n mn\n  exact (monoCF C a a1 mn).2')
for r in rows:
 a=r['alias'];src=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellOrderSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellOrder Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellOrderSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
