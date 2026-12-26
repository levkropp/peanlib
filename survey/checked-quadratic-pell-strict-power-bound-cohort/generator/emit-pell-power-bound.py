from pathlib import Path
import json,sys
p=Path(sys.argv[1]);cert='''  have C : PowerBoundCert := by
    refine ⟨?_,?_⟩
    · intro b n no
      exact Replay.exportedNegative (fun f _=>f b n no)
    · intro a b n z hb hn h hp no
      exact Replay.exportedNegative (fun _ f=>f a b n z hb hn h hp no)
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('eq_pow_of_pell_lem','{a b n:Nat} (hb:b≠0) (hn:n≠0) (h:Nat.pow b n<a) : ((Nat.pow b n:Nat):Int) < 2*(a:Int)*b-(b:Int)*b-1','  exact boundCF C hb hn h')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellPowerBoundSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPowerBound Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellPowerBoundSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
