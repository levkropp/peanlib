from pathlib import Path
import json,sys,itertools
base=Path(__file__).parent;dest=Path(sys.argv[1]);dest.mkdir(parents=True,exist_ok=True); plan=json.loads((base/'norm-mul-plan.json').read_text()); row=plan['rows'][0]; claims=plan['claims']; N=len(claims); vs=plan['variables']; l,r=claims[0]
# Reuse independently checked host encoding expression and conjunction projection generators.
src=(base/'emit-quad.py').read_text(); exec(src[src.index('def variables'):src.index('for row in rows:')]);
def leaf(bits,indent):
 index=plan['cases'].index(list(bits)); args=' '.join(f'({x}+1)' if bit else x for x,bit in zip(vs,bits)); return ' '*indent+'exact Replay.exportedNegative '+projector(index,args)+'\n'
def tree(bits,i,indent):
 if i==len(vs): return leaf(bits,indent)
 x=vs[i]; pad=' '*indent
 return f'{pad}cases {x} with\n{pad}| ofNat {x} =>\n'+tree(bits+[0],i+1,indent+2)+f'{pad}| negSucc {x} =>\n'+tree(bits+[1],i+1,indent+2)
t='''theorem norm_mul {d:Int} (n m:Zsqrtd d) : qnorm(qmul n m)=qnorm n*qnorm m := by
  cases n with
  | mk x y =>
    cases m with
    | mk u v =>
'''+f'''      have h : {ev(l)}={ev(r)} := by
        have E : Eqv {code(l)} {code(r)} := by
          unfold Eqv
          apply Decidable.byContradiction
          intro no
'''+tree([],0,10)+f'''        exact {decode(l)}.symm.trans (((eqv_iff _ _).mp E).trans {decode(r)})
      exact h
'''
(dest/'QuadPort_norm_mul.lean').write_text('import Replay\nimport QuadSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed\n'+t+'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Zsqrtd.norm_mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.norm_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Zsqrtd.norm_mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.norm_mul
 unless ax.isEmpty do throwError "Axioms in Zsqrtd.norm_mul: {ax}"
 logInfo "exact zero-axiom: Zsqrtd.norm_mul"
''');row['theorem']=t;(dest/'proposals.json').write_text(json.dumps([row],indent=2)); (dest/'RawTypeAudit.lean').write_text('''import QuadSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let name := `Zsqrtd.norm_mul
  let c ← getConstInfo name
  let mut ax : Array Name := #[]
  for d in c.type.getUsedConstants do
    for a in ← collectAxioms d do
      unless ax.contains a do ax := ax.push a
  logInfo m!"RAW_TYPE {name}: {ax}"
''')
