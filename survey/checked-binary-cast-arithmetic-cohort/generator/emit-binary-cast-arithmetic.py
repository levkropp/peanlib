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
add('PosNum.succ_to_nat','(a:PosNum) : pVal (PosNum.succ a)=pVal a+1','exact pSuccCF C a')
add('PosNum.add_to_nat','(a b:PosNum) : pVal (a+b)=pVal a+pVal b','exact pAddCF C a b')
add('PosNum.mul_to_nat','(a b:PosNum) : pVal (a*b)=pVal a*pVal b','exact pMulCF C a b')
add('PosNum.to_nat_pos','(a:PosNum) : 0<pVal a','exact pPosCF C a')
add('PosNum.bit_to_nat','(b:Bool) (a:PosNum) : pVal (PosNum.bit b a)=Nat.bit b (pVal a)','exact pBitCF C b a')
add('Num.bit_to_nat','(b:Bool) (a:Num) : nVal (Num.bit b a)=Nat.bit b (nVal a)','exact nBitCF C b a')
add("Num.succ'_to_nat","(a:Num) : pVal (Num.succ' a)=nVal a+1",'exact nSuccPCF C a')
add('Num.succ_to_nat','(a:Num) : nVal (Num.succ a)=nVal a+1','exact nSuccCF C a')
add('Num.add_to_nat','(a b:Num) : nVal (Num.add a b)=nVal a+nVal b','exact nAddCF C a b')
add('Num.mul_to_nat','(a b:Num) : nVal (Num.mul a b)=nVal a*nVal b','exact nMulCF C a b')
add('PosNum.to_nat_inj','{a b:PosNum} : pVal a=pVal b↔a=b','exact pEqNatCF C a b')
add('Num.to_nat_inj','{a b:Num} : nVal a=nVal b↔a=b','exact nEqNatCF C a b')
add('Num.toNat_injective',': ∀ {a b:Num},nVal a=nVal b→a=b','exact fun {a b}=> (nEqNatCF C a b).mp')
add('PosNum.lt_iff_cmp','{a b:PosNum} : pLt a b↔pCmpClean a b=.lt','exact pLtCmpCF C a b')
add('Num.lt_iff_cmp','{a b:Num} : nLt a b↔nCmpClean a b=.lt','exact nLtCmpCF C a b')
add('PosNum.pred_to_nat','{a:PosNum} (h:pLt .one a) : pVal a.pred=Nat.pred (pVal a)','exact pPredCF C a h')
add("Num.ofNat'_bit",'(b:Bool) (a:Nat) : ofNatClean (Nat.bit b a)=cond b Num.bit1 Num.bit0 (ofNatClean a)','exact ofNatBitCF C b a')
add("Num.ofNat'_succ",'{a:Nat} : ofNatClean (a+1)=Num.add (ofNatClean a) 1','exact ofNatSuccCF C a')
add("Num.add_ofNat'",'(a b:Nat) : ofNatClean (a+b)=Num.add (ofNatClean a) (ofNatClean b)','exact ofNatAddCF C a b')
add('Num.add_of_nat','(a b:Nat) : ofNatClean (a+b)=Num.add (ofNatClean a) (ofNatClean b)','exact ofNatAddCF C a b')
add("PosNum.of_to_nat'",'(a:PosNum) : ofNatClean (pVal a)=Num.pos a','exact pOfNatInverseCF C a')
add('PosNum.of_to_nat','(a:PosNum) : ofNatClean (pVal a)=Num.pos a','exact pOfNatInverseCF C a')
add("Num.of_to_nat'",'(a:Num) : ofNatClean (nVal a)=a','exact ofNatInverseCF C a')
add('Num.of_to_nat','(a:Num) : ofNatClean (nVal a)=a','exact ofNatInverseCF C a')
add('Num.to_of_nat','(a:Nat) : nVal (ofNatClean a)=a','exact ofNatCF C a')
add('Num.of_nat_inj','{a b:Nat} : ofNatClean a=ofNatClean b↔a=b','exact ofNatInjCF C a b')
add('Num.dvd_to_nat','(a b:Num) : nVal a∣nVal b↔numDvd a b','exact nDvdCF C a b')
add('PosNum.dvd_to_nat','{a b:PosNum} : pVal a∣pVal b↔numDvd (.pos a) (.pos b)','exact nDvdCF C (.pos a) (.pos b)')
add('ZNum.dvd_to_int','(a b:ZNum) : zInt a∣zInt b↔∃ t:ZNum,b=ZNum.mul a t','exact zDvdCF C a b')
add('ZNum.mul_to_int','(a b:ZNum) : zInt (ZNum.mul a b)=zInt a*zInt b','exact zMulCF C a b')
add('Num.add_toZNum','(a b:Num) : (Num.add a b).toZNum=ZNum.add a.toZNum b.toZNum','exact addToZCF C a b')
add("Num.succ_ofInt'",'(a:Int) : ofIntClean (a+1)=ZNum.add (ofIntClean a) 1','exact ofIntSuccCF C a')
add("ZNum.ofInt'_neg",'(a:Int) : ofIntClean (-a)=ZNum.zNeg (ofIntClean a)','exact ofIntNegCF C a')
add('ZNum.neg_of_int','(a:Int) : intCastClean (-a)=ZNum.zNeg (intCastClean a)','exact castNegCF C a')
add("ZNum.of_to_int'",'(a:ZNum) : ofIntClean (zInt a)=a','exact ofIntInverseCF C a')
add('ZNum.of_to_int','(a:ZNum) : intCastClean (zInt a)=a','exact castFromIntCF C a')
add('ZNum.to_of_int','(a:Int) : zInt (intCastClean a)=a','exact castToIntCF C a')
add('ZNum.abs_toZNum','(a:Num) : a.toZNum.abs=a','exact absToZCF C a')
add('Num.ofZNum_toNat','(a:ZNum) : nVal (Peanlib.CheckedBinaryCast.ofZClean a)=Int.toNat (zInt a)','exact ofZNumCF C a')
add("Num.ofZNum'_toNat","(a:ZNum) : Option.map nVal (Num.ofZNum' a)=Int.toNat? (zInt a)",'exact ofZNumOptCF C a')
parts=[]
for r in rows:
 a=r['alias'];s=r['source'];body='namespace Peanlib.CheckedQuadPort\nopen Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast\n'+r['theorem']+f'''end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``{s}
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.{a}
 let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {s}"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.{a}
 unless ax.isEmpty do throwError "Axioms in {s}: {{ax}}"
 logInfo "exact zero-axiom: {s}"
'''
 header='import Replay\nimport BinaryCastArithmeticSupport\nimport Lean.Util.CollectAxioms\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096\n'
 (p/f'QuadPort_{a}.lean').write_text(header+body);parts.append(body)
(p/'GroupedPort.lean').write_text(header+'\n'.join(parts))
(p/'proposals.json').write_text(json.dumps(rows,indent=2));(p/'RawTypeAudit.lean').write_text('import BinaryCastArithmeticSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
