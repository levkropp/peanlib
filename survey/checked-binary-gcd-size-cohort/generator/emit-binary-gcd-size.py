from pathlib import Path
import json,sys
p=Path(sys.argv[1]); specs=[
('a b p n e f P N h k',True),('a b p h',False),('a b n h',False),('a d q r h hr',False),('a d q r t h hr he',False),
('a d q r e hr he hb',False),('a d hp',False),('a d q r p z h k',False),('a b h',True),('d a',False),('a',False),('a',False),('a p h hp',True)]
specs+= [(x,False) for x in ['a b e f h he hf','a b e f h hef','a e h','a b h','a b h','a b','a e he','a p e ha he','a b p q ha hb']]+[('a b hab h',True)]+[(x,False) for x in ['a b p q r ha hab hr hsplit hbound','a b q r g hr hsplit hg','b','a b g hg','b n','a n m x y ha hnm hx hy','a n x hx m y hy']]
def sel(i,body):
    if i==len(specs)-1:
        x='fun _ claim=>'+body
        for n in range(i-2,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    else:
        x='fun claim _=>'+body
        for n in range(i-1,-1,-1):x=f'fun _ t{n}=>t{n} ({x})'
    return x
cert='  have B : BinaryCert := by\n    refine ⟨'+','.join('?_' for _ in specs[:13])+'⟩\n'
for i,(args,stable) in enumerate(specs):
  if i==13:cert+='  have K : CmpCert := by\n    refine ⟨'+','.join('?_' for _ in specs[13:19])+'⟩\n'
  if i==19:cert+='  have C : GcdCert := by\n    refine ⟨B,K,'+','.join('?_' for _ in specs[19:])+'⟩\n'
  if stable:cert+=f'    · intro {args}\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n'
  else:cert+=f'    · intro {args} no\n      exact Replay.exportedNegative ({sel(i,"claim "+args+" no")})\n'
rows=[]
def add(src,typ,proof):
 alias=src.replace('.','_').replace("'",'prime')
 rows.append(dict(source=src,alias=alias,type=typ,theorem='theorem '+alias+' '+typ+' := by\n'+cert+'  '+proof+'\n'))
for t,u in [('PosNum','p'),('Num','n')]:
 add(t+'.size_to_nat',f'(a:{t}) : {u}Val a.size=cleanSize ({u}Val a)',f'exact {u}SizeCF C a')
 add(t+'.size_eq_natSize',f'(a:{t}) : {u}Val a.size=a.natSize',f'exact {u}SizeEqCF C a')
 add(t+'.natSize_to_nat',f'(a:{t}) : a.natSize=cleanSize ({u}Val a)',f'exact {u}NatSizeCF C a')
add('PosNum.natSize_pos','(a:PosNum) : 0<a.natSize','exact pSizePosCF C a')
add('Num.gcd_to_nat_aux','{n:Nat} {a b:Num} (ab:nLe a b) (h:(Num.mul a b).natSize≤n) : nVal (gcdAuxClean n a b)=Nat.gcd (nVal a) (nVal b)','exact gcdAuxCF C ab h')
add('Num.gcd_to_nat','(a b:Num) : nVal (gcdClean a b)=Nat.gcd (nVal a) (nVal b)','exact gcdCF C a b')
add('ZNum.gcd_to_nat','(a b:ZNum) : nVal (gcdClean a.abs b.abs)=Int.gcd (zInt a) (zInt b)','exact zGcdCF C a b')
add('PosNum.to_nat_eq_succ_pred',"(a:PosNum) : pVal a=nVal a.pred'+1",'exact pPredInvCF C a')
add('PosNum.to_int_eq_succ_pred',"(a:PosNum) : pInt a=Int.ofNat (nVal a.pred')+1",'exact pIntPredCF C a')
add('ZNum.abs_to_nat','(a:ZNum) : nVal a.abs=Int.natAbs (zInt a)','exact absCF C a')
add('ZNum.to_int_inj','{a b:ZNum} : zInt a=zInt b↔a=b','exact zIntInjCF C a b')
add('ZNum.div_to_int','(a b:ZNum) : zInt (ZNum.div a b)=Int.ediv (zInt a) (zInt b)','exact zDivCF C a b')
add('ZNum.mod_to_int','(a b:ZNum) : zInt (ZNum.mod a b)=Int.emod (zInt a) (zInt b)','exact zModCF C a b')
add('ZNum.div_zero','(a:ZNum) : ZNum.div a .zero=.zero','exact zDivZeroCF C a')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport BinaryGcdSizeSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import BinaryGcdSizeSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
