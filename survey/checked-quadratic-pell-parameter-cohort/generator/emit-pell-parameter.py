from pathlib import Path
import json,sys
p=Path(sys.argv[1]);cert='''  have C : ParamCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d h s
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun f _=>no (f a d h s))
    · intro a d h s no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d h s no))
    · intro A B h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>no (f A B h))))
    · intro A B h no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f A B h no)))
''';A='{a:Nat} (a1:1<a) : ';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('d_pos',A+'0<a*a-1','  exact dPosCF C a a1')
add('dz_val',A+'Int.ofNat (a*a-1)=Int.ofNat a*Int.ofNat a-1','  exact dzCF C a a1')
add('isPell_nat','{a:Nat} (a1:1<a) {x y:Nat} : isPellClean (⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat (a*a-1))) ↔ x*x-(a*a-1)*y*y=1','  exact isPellNatCF C a a1 x y')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellParameterSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellParameter Peanlib.CheckedPellRecurrence Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellParameterSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
