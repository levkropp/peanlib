from pathlib import Path
import sys,json
p=Path(sys.argv[1]);A='{a:Nat} (a1:1<a)';cert='''  have C : InvCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d prm n x y h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ f=>no (f a d prm n x y h))
''';rows=[]
def add(name,ty,proof):rows.append(dict(source='Pell.'+name,alias=name,type=ty,theorem='theorem '+name+' '+ty+' := by\n'+cert+proof+'\n'))
add('pell_eq',A+' (n:Nat) : xnClean a a1 n*xnClean a a1 n-(a*a-1)*ynClean a a1 n*ynClean a a1 n=1','  exact natSubOne (normNatCF C a a1 n)')
add('pell_eqz',A+' (n:Nat) : xzClean a a1 n*xzClean a a1 n-Int.ofNat (a*a-1)*yzClean a a1 n*yzClean a a1 n=1','  exact normIntCF C a a1 n')
add('isPell_pellZd',A+' (n:Nat) : isPellClean (pellZdClean a a1 n)','  exact normIntCF C a a1 n')
add('isPell_one',A+' : isPellClean (⟨Int.ofNat a,1⟩:Zsqrtd (Int.ofNat (a*a-1)))','  exact normOneCF C a a1')
for r in rows:
 a=r['alias'];src=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellInvariantSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedPellRecurrence Peanlib.CheckedPellInvariant Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import PellInvariantSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
