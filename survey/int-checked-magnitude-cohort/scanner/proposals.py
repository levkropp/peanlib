from pathlib import Path
import json
w=Path(__file__).parent
one='(Decidable.byContradiction (fun no=>Replay.exportedNegative (fun h _=>no h)))'
neg='(fun a b=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun _ k=>k (fun h _=>no (h a b)))))'
mul='(fun a b c d=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun _ k=>k (fun _ j=>j (fun h _=>no (h a b c d))))))'
sq='(fun n no=>Replay.exportedNegative (fun _ k=>k (fun _ j=>j (fun _ h=>h n no))))'
rows=[]
def row(s,a,t,p):rows.append(dict(source=s,alias=a,theorem=f'theorem {a} {t} :=\n  {p}'))
row("ZMod.val_one'","val_one_zero",': (Int.ofNat 1).natAbs=1',one)
row("ZMod.val_neg'","val_neg_zero",'{n:Int} : (-n).natAbs=n.natAbs',f'negMagCF {neg} n')
row("ZMod.val_mul'","val_mul_zero",'{m n:Int} : (m*n).natAbs=m.natAbs*n.natAbs',f'mulMagCF {mul} m n')
row("Int.natAbs_abs","natAbs_abs",'(a:Int) : (absClean a).natAbs=a.natAbs',f'absMagCF {neg} a')
row("Int.natAbs_le_self_sq","natAbs_le_self_sq",'(a:Int) : Int.ofNat a.natAbs≤Int.pow a 2',f'magSquareLeCF {sq} a')
row("Int.le_self_sq","le_self_sq",'(b:Int) : b≤Int.pow b 2',f'squareLeCF {sq} b')
for r in rows:
 src=r['source'];a=r['alias']
 (w/f'MagnitudePort_{a}.lean').write_text('import MagnitudeSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedMagnitudePort\nopen Peanlib.CheckedMagnitude\n'+r['theorem']+f'''
end Peanlib.CheckedMagnitudePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedMagnitudePort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedMagnitudePort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import MagnitudeSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
