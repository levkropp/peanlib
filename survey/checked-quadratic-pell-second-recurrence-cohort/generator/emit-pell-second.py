from pathlib import Path
import json,sys
p=Path(sys.argv[1]);A='{a:Nat} (a1:1<a) (n:Nat) : ';cert='''  have C : SecondCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d n x y u v z w prm h0 h1 h2 no
      exact Replay.exportedNegative (fun _ f=>f a d n x y u v z w prm h0 h1 h2 no)
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
x='xnClean a a1 (n+2)+xnClean a a1 n=2*a*xnClean a a1 (n+1)';y='ynClean a a1 (n+2)+ynClean a a1 n=2*a*ynClean a a1 (n+1)'
add('xy_succ_succ',A+x+' ∧ '+y,'  exact secondCF C a a1 n')
add('xn_succ_succ',A+x,'  exact (secondCF C a a1 n).1')
add('yn_succ_succ',A+y,'  exact (secondCF C a a1 n).2')
add('xz_succ_succ',A+'xzClean a a1 (n+2)=Int.ofNat (2*a)*xzClean a a1 (n+1)-xzClean a a1 n','  exact (secondIntCF C a a1 n).1')
add('yz_succ_succ',A+'yzClean a a1 (n+2)=Int.ofNat (2*a)*yzClean a a1 (n+1)-yzClean a a1 n','  exact (secondIntCF C a a1 n).2')
add('pellZd_succ_succ',A+'pAdd (pellZdClean a a1 (n+2)) (pellZdClean a a1 n)=pMul ⟨Int.ofNat (2*a),0⟩ (pellZdClean a a1 (n+1))','  exact secondZdCF C a a1 n')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellSecondSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSecond Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellSecondSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
