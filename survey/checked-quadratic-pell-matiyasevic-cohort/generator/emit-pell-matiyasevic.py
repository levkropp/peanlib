from pathlib import Path
import json,sys
p=Path(sys.argv[1]);cert='''  have C : MatCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d x y hg no
      exact Replay.exportedNegative (fun _ T=>T (fun f _=>f a d x y hg no))
    · intro a d a1 n x y hg no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun f _=>f a d a1 n x y hg no)))
    · intro u y a hu hy hc no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun f _=>f u y a hu hy hc no))))
    · intro a d k x y hx hy u v a1 prm kp hg hi ho no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun _ W=>W (fun f _=>f a d k x y hx hy u v a1 prm kp hg hi ho no)))))
    · intro a d k x y u b e s t b1 pa pb ha hb bm ba no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun _ W=>W (fun _ X=>X (fun f _=>f a d k x y u b e s t b1 pa pb ha hb bm ba no))))))
    · intro a d k x y u v b e s t a1 pa ky nxy nuv nst b1 pb bm ba vp yv sx tk no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun _ W=>W (fun _ X=>X (fun _ f=>f a d k x y u v b e s t a1 pa ky nxy nuv nst b1 pb bm ba vp yv sx tk no))))))
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('matiyasevic','{a k x y:Nat} : MatLHS a k x y ↔ MatRHS a k x y','  exact fullCF C')
for r in rows:
 a=r['alias'];s=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellMatiyasevicSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellMatiyasevic Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellMatiyasevicSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
