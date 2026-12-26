from pathlib import Path
import sys,json
p=Path(sys.argv[1]);A='{a:Nat} (a1:1<a) ';cert='''  have C : DivCert := by
    refine ⟨?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m x y p k z w q no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d m x y p k z w q no))
    · intro a d m n x y z w a1 prm p q no
      exact Replay.exportedNegative (fun _ t=>t (fun _ f=>f a d m n x y z w a1 prm p q no))
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('y_mul_dvd',A+'(n k:Nat) : ynClean a a1 n ∣ ynClean a a1 (n*k)','  exact mulDvdCF C a a1 n k')
add('y_dvd_iff',A+'(m n:Nat) : ynClean a a1 m ∣ ynClean a a1 n ↔ m ∣ n','  exact dvdIffCF C a a1 m n')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellDivisibilitySupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellDivisibility Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellDivisibilitySupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
