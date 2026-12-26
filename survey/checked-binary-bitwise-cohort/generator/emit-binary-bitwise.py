from pathlib import Path
import json,sys
p=Path(sys.argv[1]); specs=[
('a b p n e f P N h k',True),('a b p h',False),('a b n h',False),('a d q r h hr',False),('a d q r t h hr he',False),
('a d q r e hr he hb',False),('a d hp',False),('a d q r p z h k',False),('a b h',True),('d a',False),('a',False),('a',False),('a p h hp',True)]
specs+= [(x,False) for x in ['a b e f h he hf','a b e f h hef','a e h','a b h','a b h','a b','a e he','a p e ha he','a b p q ha hb']]+[('a b hab h',True)]+[(x,False) for x in ['a b p q r ha hab hr hsplit hbound','a b q r g hr hsplit hg','b','a b g hg','b n','a n m x y ha hnm hx hy','a n x hx m y hy']]
specs += [(x,True) for x in ['a','a b','a b','a b','a b','a b','a b','a']]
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
  if i==19:cert+='  have G : GcdCert := by\n    refine ⟨B,K,'+','.join('?_' for _ in specs[19:30])+'⟩\n'
  if i==30:cert+='  have C : CastCert := by\n    refine ⟨G,'+','.join('?_' for _ in specs[30:])+'⟩\n'
  if stable:cert+=f'    · intro {args}\n      apply Decidable.byContradiction\n      intro no\n      exact Replay.exportedNegative ({sel(i,"no (claim "+args+")")})\n'
  else:cert+=f'    · intro {args} no\n      exact Replay.exportedNegative ({sel(i,"claim "+args+" no")})\n'
rows=[]
def add(src,typ,proof):
 alias=src.replace('.','_').replace("'",'prime')
 rows.append(dict(source=src,alias=alias,type=typ,theorem='theorem '+alias+' '+typ+' := by\n'+cert+'  '+proof+'\n'))
add('PosNum.shiftl_succ_eq_bit0_shiftl','(a:PosNum) (n:Nat) : PosNum.shiftl a n.succ=PosNum.bit0 (PosNum.shiftl a n)','exact pShiftNextCF C a n')
add('Num.castNum_shiftLeft','(a:Num) (n:Nat) : nVal (Num.shiftl a n)=Nat.shiftLeft (nVal a) n','exact nShiftCF C a n')
add('Num.castNum_shiftRight','(a:Num) (n:Nat) : nVal (Num.shiftr a n)=Nat.shiftRight (nVal a) n','exact nShiftrCF C a n')
add('Num.castNum_testBit','(a:Num) (n:Nat) : Num.testBit a n=cleanTest (nVal a) n','exact nTestCF C a n')
add('Num.castNum_or','(a b:Num) : nVal (nLorClean a b)=cleanNatBitwise or (nVal a) (nVal b)','exact lorCF C a b')
add('Num.castNum_and','(a b:Num) : nVal (nLandClean a b)=cleanNatBitwise and (nVal a) (nVal b)','exact landCF C a b')
add('Num.castNum_ldiff','(a b:Num) : nVal (nLdiffClean a b)=cleanNatBitwise diffBool (nVal a) (nVal b)','exact ldiffCF C a b')
add('Num.castNum_xor','(a b:Num) : nVal (Num.lxor a b)=cleanNatBitwise xor (nVal a) (nVal b)','exact xorCF C a b')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport BinaryBitwiseSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import BinaryBitwiseSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
