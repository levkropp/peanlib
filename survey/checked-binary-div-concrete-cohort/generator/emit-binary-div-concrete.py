from pathlib import Path
import json,sys
p=Path(sys.argv[1]); specs=[
('a b p n e f P N h k',True),('a b p h',False),('a b n h',False),('a d q r h hr',False),('a d q r t h hr he',False),
('a d q r e hr he hb',False),('a d hp',False),('a d q r p z h k',False),('a b h',True),('d a',False),('a',False),('a',False),('a p h hp',True)]
def sel(i,body):
    if i==len(specs)-1:
        x='fun _ claim=>'+body
        for n in range(i-2,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    else:
        x='fun claim _=>'+body
        for n in range(i-1,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    return x
cert='  have C : BinaryCert := by\n    refine ⟨'+','.join('?_' for _ in specs)+'⟩\n'
for i,(args,stable) in enumerate(specs):
  if stable:cert+=f'    · intro {args}\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n'
  else:cert+=f'    · intro {args} no\n      exact Replay.exportedNegative ({sel(i,"claim "+args+" no")})\n'
rows=[]
def add(src,typ,proof):
 alias=src.replace('.','_').replace("'",'prime')
 rows.append(dict(source=src,alias=alias,type=typ,theorem='theorem '+alias+' '+typ+' := by\n'+cert+'  '+proof+'\n'))
add('Num.sub_to_nat','(a b:Num) : nVal (subClean a b)=nVal a-nVal b','exact subCF C a b')
add('PosNum.divMod_to_nat_aux','{n d:PosNum} {q r:Num} (h:nVal r+pVal d*(nVal q+nVal q)=pVal n) (hr:nVal r<2*pVal d) : nVal (PosNum.divModAux d q r).2+pVal d*nVal (PosNum.divModAux d q r).1=pVal n ∧ nVal (PosNum.divModAux d q r).2<pVal d','exact auxCF C n d q r h hr')
add('PosNum.divMod_to_nat','(d n:PosNum) : pVal n/pVal d=nVal (PosNum.divMod d n).1 ∧ pVal n%pVal d=nVal (PosNum.divMod d n).2','exact divModCF C d n')
add("PosNum.div'_to_nat","(n d:PosNum) : nVal (PosNum.div' n d)=pVal n/pVal d","exact (divModCF C d n).1.symm")
add("PosNum.mod'_to_nat","(n d:PosNum) : nVal (PosNum.mod' n d)=pVal n%pVal d","exact (divModCF C d n).2.symm")
add('Num.div_to_nat','(a b:Num) : nVal (numDivClean a b)=nVal a/nVal b','exact numDivCF C a b')
add('Num.mod_to_nat','(a b:Num) : nVal (numModClean a b)=nVal a%nVal b','exact numModCF C a b')
add('Num.div_zero','(a:Num) : numDivClean a .zero=.zero','exact numDivZeroCF C a')
add('Num.mod_zero','(a:Num) : numModClean a .zero=a','exact numModZeroCF C a')
add("PosNum.pred'_to_nat","(a:PosNum) : nVal (PosNum.pred' a)=Nat.pred (pVal a)","exact predValue C a")
add("PosNum.pred'_succ'","(a:Num) : PosNum.pred' (Num.succ' a)=a","exact predSuccCF C a")
add("PosNum.succ'_pred'","(a:PosNum) : Num.succ' (PosNum.pred' a)=a","exact succPredCF C a")
add('Num.pred_to_nat','(a:Num) : nVal (Num.pred a)=Nat.pred (nVal a)','exact numPredCF C a')
add('Num.ppred_to_nat','(a:Num) : Option.map nVal (Num.ppred a)=Nat.ppred (nVal a)','exact numPpredCF C a')
add('Num.dvd_iff_mod_eq_zero','{a b:Num} : numDvd a b ↔ numModClean b a=.zero','exact dvdModCF C a b')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.Compare\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport BinaryDivSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import BinaryDivSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
