from pathlib import Path
import json,sys
p=Path(sys.argv[1]);cert='''  have C : ModCert := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m hp hd n x y h no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f a d m hp hd n x y h no))
    · intro a d hd n x y h no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>f a d hd n x y h no)))
    · intro a d b e m hp hq hm n x y z w hx hy no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f a d b e m hp hq hm n x y z w hx hy no)))
''';A='{a:Nat} (a1:1<a) (n:Nat) : ';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('yn_modEq_a_sub_one',A+'sameMod (a-1) (ynClean a a1 n) n','  exact modPredCF C a a1 n')
add('yn_modEq_two',A+'sameMod 2 (ynClean a a1 n) n','  exact modTwoCF C a a1 n')
add('xy_modEq_of_modEq','{a b c:Nat} (a1:1<a) (b1:1<b) (h:sameMod c a b) (n:Nat) : sameMod c (xnClean a a1 n) (xnClean b b1 n) ∧ sameMod c (ynClean a a1 n) (ynClean b b1 n)','  exact modParameterCF C a1 b1 h n')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellModularSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellModular Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellModularSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
