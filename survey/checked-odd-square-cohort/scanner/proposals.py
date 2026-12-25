from pathlib import Path
import json
w=Path(__file__).parent
rem='(fun n r h=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun f _=>no (f n r h))))'
dvd='(fun n t h no=>Replay.exportedNegative (fun _ f=>f n t h no))'
rows=[]
def row(s,a,t,p):rows.append(dict(source=s,alias=a,theorem=f'theorem {a} {t} :=\n  {p}'))
row('Int.sq_mod_four_eq_one_of_odd','int_sq_mod_four','{x:Int} (h:intOdd x) : Int.pow x 2%4=1',f'intOddSqModCF {rem} h')
row('Int.eight_dvd_sq_sub_one_of_odd','int_eight_dvd','{k:Int} (hk:intOdd k) : (8:Int)∣Int.pow k 2-1',f'intOddSqDvdCF {dvd} hk')
row('Nat.eight_dvd_sq_sub_one_of_odd','nat_eight_dvd','{k:Nat} (hk:natOdd k) : 8∣Nat.pow k 2-1',f'natOddSqDvdCF {dvd} hk')
for r in rows:
 src=r['source'];a=r['alias']
 (w/f'OddSquarePort_{a}.lean').write_text('import OddSquareSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedOddSquarePort\nopen Peanlib.CheckedOddSquare\n'+r['theorem']+f'''
end Peanlib.CheckedOddSquarePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedOddSquarePort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedOddSquarePort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import OddSquareSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
