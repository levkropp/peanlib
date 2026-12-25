from pathlib import Path
import sys,json
p=Path(sys.argv[1]);N=8
def project(i,args,j=0):
 if j==N-2:return f'(fun f{j} t{j} => '+args(f'f{j}' if i==j else f't{j}')+')'
 if i==j:return f'(fun f{j} _ => '+args(f'f{j}')+')'
 return f'(fun _ t{j} => t{j} '+project(i,args,j+1)+')'
cert='  have H : NormCert := by\n    intro k a b\n    refine ⟨?_,?_,?_,?_⟩\n'+''.join('    · unfold Eqv\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative '+project(i,lambda f:f'no ({f} k a b)')+'\n' for i in range(4))
rows=[]
def row(alias,ty,body):rows.append(dict(source='Zsqrtd.'+alias,alias=alias,type=ty,theorem='theorem '+alias+' '+ty+' := by\n'+cert+body))
mag='d.natAbs n.re.natAbs n.im.natAbs'; V=f'  have V := normValueCF H d hd n.re n.im\n';hpos=f'  have hp : 0≤magNorm {mag} := (negLeIff _ _).mp (fun no => Replay.exportedNegative '+project(4,lambda f:f'{f} {mag} no')+')\n'
row('norm_nonneg','{d:Int} (hd:d≤0) (n:Zsqrtd d) : (0:Int)≤qnorm n',V+hpos+'  change (0:Int)≤n.re*n.re-d*n.im*n.im\n  rw [V]\n  exact natLeIntZero hp\n')
row('abs_norm','{d:Int} (hd:d≤0) (n:Zsqrtd d) : absClean (qnorm n)=qnorm n',V+'  change absClean (n.re*n.re-d*n.im*n.im)=n.re*n.re-d*n.im*n.im\n  rw [V]\n  exact absNat _\n')
body='''  have V := normValueCF H d (strictNegNonpos hd) z.re z.im
  constructor
  · intro h
    have hn : magNorm d.natAbs z.re.natAbs z.im.natAbs=0 := Int.ofNat.inj (V.symm.trans h)
    have hp : 1≤d.natAbs := magPositive hd
'''
for i,v in [(5,'re'),(6,'im')]:body+=f'''    have h{v} : z.{v}.natAbs=0 := by
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative {project(i,lambda f:f'no ({f} d.natAbs z.re.natAbs z.im.natAbs ((negLeIff _ _).mpr hp) hn)')}
'''
body+='''    cases z with
    | mk a b => exact congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) (magZero hre) (magZero him)
  · intro hz
    cases hz
    have e : magNorm d.natAbs 0 0=0 := by
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative '''+project(7,lambda f:f'no ({f} d.natAbs 0 0 rfl rfl)')+'''
    exact V.trans (congrArg Int.ofNat e)
'''
row('norm_eq_zero_iff','{d:Int} (hd:d<0) (z:Zsqrtd d) : qnorm z=0 ↔ z=qzero d',body)
for r in rows:
 a=r['alias']; src=r['source'];(p/f'QuadPort_{a}.lean').write_text('import Replay\nimport NormNonposSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedQuadNorm\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import NormNonposSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
