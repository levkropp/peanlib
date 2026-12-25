from pathlib import Path
import json,sys
p=Path(sys.argv[1]);N=6
def pr(idx,args,i=0):
 if i==N-2:return f'(fun f{i} t{i} => '+(f'f{i}' if idx==i else f't{i}')+' '+args+' no)'
 if i==idx:return f'(fun f{i} _ => f{i} '+args+' no)'
 return f'(fun _ t{i} => t{i} '+pr(idx,args,i+1)+')'
forms=['a d','a d x y p','a d n x y p','a d n','a d n x y z w p q','a d n x y z w p q'];cert='  have C : PellCert := by\n    refine ⟨?_,?_,?_,?_,?_,?_⟩\n'+''.join('    · intro '+args+' no\n      exact Replay.exportedNegative '+pr(i,args)+'\n' for i,args in enumerate(forms))
A='{a:Nat} (a1:1<a)';d='(a*a-1)';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('xn_zero',A+' : xnClean a a1 0=1','  exact (baseCF C a '+d+').1')
add('yn_zero',A+' : ynClean a a1 0=0','  exact (baseCF C a '+d+').2')
add('xn_one',A+' : xnClean a a1 1=a','  exact (oneCF C a '+d+').1')
add('yn_one',A+' : ynClean a a1 1=1','  exact (oneCF C a '+d+').2')
add('xn_succ',A+' (n:Nat) : xnClean a a1 (n+1)=xnClean a a1 n*a+(a*a-1)*ynClean a a1 n','  exact (nextCF C a '+d+' n).1')
add('yn_succ',A+' (n:Nat) : ynClean a a1 (n+1)=xnClean a a1 n+ynClean a a1 n*a','  exact (nextCF C a '+d+' n).2')
add('xz_succ',A+' (n:Nat) : xzClean a a1 (n+1)=xzClean a a1 n*Int.ofNat a+Int.ofNat (a*a-1)*yzClean a a1 n','  exact congrArg Int.ofNat (nextCF C a '+d+' n).1')
add('yz_succ',A+' (n:Nat) : yzClean a a1 (n+1)=xzClean a a1 n+yzClean a a1 n*Int.ofNat a','  exact congrArg Int.ofNat (nextCF C a '+d+' n).2')
add('pell_val',A+' (n:Nat) : pellClean a a1 n=(xnClean a a1 n,ynClean a a1 n)','  exact pairValCF C a '+d+' n')
add('re_pellZd',A+' (n:Nat) : (pellZdClean a a1 n).re=Int.ofNat (xnClean a a1 n)','  exact congrArg (fun p:Nat×Nat=>Int.ofNat p.1) (pairValCF C a '+d+' n)')
add('im_pellZd',A+' (n:Nat) : (pellZdClean a a1 n).im=Int.ofNat (ynClean a a1 n)','  exact congrArg (fun p:Nat×Nat=>Int.ofNat p.2) (pairValCF C a '+d+' n)')
add('pellZd_succ',A+' (n:Nat) : pellZdClean a a1 (n+1)=pMul (pellZdClean a a1 n) ⟨Int.ofNat a,1⟩','''  have N := nextCF C a (a*a-1) n
  change (⟨Int.ofNat (xnClean a a1 (n+1)), Int.ofNat (ynClean a a1 (n+1))⟩ : Zsqrtd (Int.ofNat (a*a-1))) =
    ⟨Int.ofNat (xnClean a a1 n*a+(a*a-1)*ynClean a a1 n*1), Int.ofNat (xnClean a a1 n*1+ynClean a a1 n*a)⟩
  rw [Nat.mul_one ((a*a-1)*ynClean a a1 n),Nat.mul_one (xnClean a a1 n)]
  exact congrArg₂ (fun x y:Nat=>(⟨Int.ofNat x,Int.ofNat y⟩ : Zsqrtd (Int.ofNat (a*a-1)))) N.1 N.2''')
for r in rows:
 a=r['alias'];src=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellRecurrenceSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellRecurrenceSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
