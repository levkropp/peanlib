from pathlib import Path
import json,sys
base=Path(__file__).parent;group=sys.argv[1];dest=Path(sys.argv[2]);dest.mkdir(parents=True,exist_ok=True)
plan=json.load(open(base/f'{group}-plan.json'));claims=plan['claims'];N=len(claims);rows=plan['rows']
def variables(e,l):
 if e[0]=='v':
  if e[1] not in l:l.append(e[1])
 elif e[0]!='c':
  for s in e[1:]:variables(s,l)
 return l
def ev(e):
 t=e[0]
 if t=='v':return '('+e[1]+')'
 if t=='c':return '('+str(e[1])+':Int)'
 if t=='neg':return '(-'+ev(e[1])+')'
 return '('+ev(e[1])+{'add':'+','sub':'-','mul':'*'}[t]+ev(e[2])+')'
def code(e):
 t=e[0]
 if t=='v':return f'(encode {ev(e)})'
 if t=='c':return f'(natCode {e[1]})' if e[1]>=0 else f'(rawNeg (natCode {-e[1]}))'
 if t=='neg':return '(rawNeg '+code(e[1])+')'
 if t=='sub':return '(rawAdd '+code(e[1])+' (rawNeg '+code(e[2])+'))'
 return '('+{'add':'rawAdd','mul':'rawMul'}[t]+' '+code(e[1])+' '+code(e[2])+')'
def decode(e):
 t=e[0]
 if t=='v':return f'(decode_encode {ev(e)})'
 if t=='c':return f'(natCode_correct {e[1]})' if e[1]>=0 else f'(neg_correct _ (natCode_correct {-e[1]}))'
 if t=='neg':return '(neg_correct _ '+decode(e[1])+')'
 if t=='sub':return '(add_correct _ _ '+decode(e[1])+' (neg_correct _ '+decode(e[2])+'))'
 return '('+{'add':'add_correct','mul':'mul_correct'}[t]+' _ _ '+decode(e[1])+' '+decode(e[2])+')'
def projector(index,args,i=0):
 if i==N-2:
  return f'(fun f{i} t{i} => no ('+(f'f{i}' if index==i else f't{i}')+(' '+args if args else '')+'))'
 if index==i:return f'(fun f{i} _ => no (f{i}'+(' '+args if args else '')+'))'
 return f'(fun _ t{i} => t{i} '+projector(index,args,i+1)+')'
for row in rows:
 a=row['alias'];src=row['source']
 proof=[]
 for j,((l,r),idx) in enumerate(zip(row['components'],row['indices'])):
  args=' '.join(f'(encode ({x})).{part}' for x in variables(r,variables(l,[])) for part in ['pos','neg'])
  proof.append(f'''  have h{j} : {ev(l)}={ev(r)} := by
    have E : Eqv {code(l)} {code(r)} := by
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative {projector(idx,args)}
    exact {decode(l)}.symm.trans (((eqv_iff _ _).mp E).trans {decode(r)})''')
 if row['pair']:
  (lr,rr),(li,ri)=row['components']
  proof.append(f'  change (⟨{ev(lr)},{ev(li)}⟩:Zsqrtd d)=⟨{ev(rr)},{ev(ri)}⟩')
  proof.append('  exact congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd d)) h0 h1')
 else:proof.append('  exact h0')
 theorem=f'theorem {a} {row["type"]} := by\n'+'\n'.join(proof)
 row['theorem']=theorem
 (dest/f'QuadPort_{a}.lean').write_text('import Replay\nimport PellSupport\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.CheckedQuadPort\nopen Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell\n'+theorem+f'''
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{src}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
 logInfo "exact zero-axiom: {src}"
''')
(dest/'proposals.json').write_text(json.dumps(rows,indent=2))
(dest/'RawTypeAudit.lean').write_text('import PellSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
