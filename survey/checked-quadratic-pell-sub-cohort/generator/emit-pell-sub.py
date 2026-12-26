from pathlib import Path
import json,sys
p=Path(sys.argv[1]);A='{a:Nat} (a1:1<a) {m n:Nat} (h:n≤m) : ';cert='''  have C : SubCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m n k x y u v z w prm hk hx hy hz no
      exact Replay.exportedNegative (fun _ f=>f a d m n k x y u v z w prm hk hx hy hz no)
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('xz_sub',A+'xzClean a a1 (m-n)=xzClean a a1 m*xzClean a a1 n-Int.ofNat (a*a-1)*yzClean a a1 m*yzClean a a1 n','  exact (subIntCF C a a1 h).1')
add('yz_sub',A+'yzClean a a1 (m-n)=xzClean a a1 n*yzClean a a1 m-xzClean a a1 m*yzClean a a1 n','  exact (subIntCF C a a1 h).2')
add('pellZd_sub',A+'pellZdClean a a1 (m-n)=pMul (pellZdClean a a1 m) (pStar (pellZdClean a a1 n))','  exact subZdCF C a a1 h')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellSubSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellSub Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellSubSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
