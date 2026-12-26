from pathlib import Path
import sys,json
p=Path(sys.argv[1]);A='{a:Nat} (a1:1<a) (n:Nat)';cert='''  have C : MultipleCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a n no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a n no))
    · intro a d m x y h k u v p j q h0 h1 h2 h3 no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>f a d m x y h k u v p j q h0 h1 h2 h3 no)))
    · intro a d m x y z w h h0 no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f a d m x y z w h h0 no)))
''';# avoid shadowing u variable inside projection binder
cert=cert.replace('fun _ u=>u (fun f _=>f a d m x y h k u v','fun _ tail=>tail (fun f _=>f a d m x y h k u v');rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('xy_modEq_yn',A+' (k:Nat) : sameMod (Nat.pow (ynClean a a1 n) 2) (xnClean a a1 (n*k)) (Nat.pow (xnClean a a1 n) k) ∧ sameMod (Nat.pow (ynClean a a1 n) 3) (ynClean a a1 (n*k)) (k*Nat.pow (xnClean a a1 n) (k-1)*ynClean a a1 n)','  exact modCF C a a1 n k')
add('ysq_dvd_yy',A+' : ynClean a a1 n*ynClean a a1 n ∣ ynClean a a1 (n*ynClean a a1 n)','  exact squareDvdCF C a a1 n')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellMultipleModSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPower Peanlib.CheckedPellMultipleMod Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellMultipleModSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
