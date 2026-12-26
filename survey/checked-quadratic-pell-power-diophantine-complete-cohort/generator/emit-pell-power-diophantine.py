from pathlib import Path
import json,sys
p=Path(sys.argv[1]);cert='''  have C : DiophantineCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro b n no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f b n no))
    · intro b k w d a y p hb hk bw kw prm hg hp no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>f b k w d a y p hb hk bw kw prm hg hp no)))
    · intro a d b k x y p t c prm hg hp ceq teq no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ W=>W (fun f _=>f a d b k x y p t c prm hg hp ceq teq no))))
    · intro b k w d z a da t c x y m p hb hk bw kw prm norm a1 pa sub teq mt hg hm hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ W=>W (fun _ f=>no (f b k w d z a da t c x y m p hb hk bw kw prm norm a1 pa sub teq mt hg hm hp)))))
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('eq_pow_of_pell','{m b k:Nat} : Nat.pow b k=m ↔ FullRHS m b k','  exact fullCF C')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellPowerDiophantineSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPowerDiophantine Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellPowerDiophantineSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
