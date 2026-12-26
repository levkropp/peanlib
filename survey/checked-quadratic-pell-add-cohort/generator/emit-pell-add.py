from pathlib import Path
import sys,json
p=Path(sys.argv[1]);A='{a:Nat} (a1:1<a) (m n:Nat) : ';cert='''  have C : AddCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m x y hm n u v z w hn hmn no
      exact Replay.exportedNegative (fun _ f=>f a d m x y hm n u v z w hn hmn no)
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('xn_add',A+'xnClean a a1 (m+n)=xnClean a a1 m*xnClean a a1 n+(a*a-1)*ynClean a a1 m*ynClean a a1 n','  exact (addCF C a (a*a-1) m n).1')
add('yn_add',A+'ynClean a a1 (m+n)=xnClean a a1 m*ynClean a a1 n+ynClean a a1 m*xnClean a a1 n','  exact (addCF C a (a*a-1) m n).2')
add('pellZd_add',A+'pellZdClean a a1 (m+n)=pMul (pellZdClean a a1 m) (pellZdClean a a1 n)','''  have H := addCF C a (a*a-1) m n
  exact congrArg₂ (fun x y:Nat=>(⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat (a*a-1)))) H.1 H.2''')
for r in rows:
 a=r['alias'];src=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellAddSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellAdd Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellAddSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
