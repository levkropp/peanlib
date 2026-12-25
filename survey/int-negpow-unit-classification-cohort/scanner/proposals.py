import json,pathlib
w=pathlib.Path('int-negpow-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntFibReplay_'
def pin(n):return r+n+'.exportedNegative'
C='Replay_zxgcd_auto_458331cfd9516096.exportedNegative';S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';I='zxgcd_auto_458331cfd9516096'
def unit(src,ty,proof):
 row(src,I,ty,proof)
 rows[-1]['secondary']=['divext_auto_8023228f2c6e6f69']
unit('units_natAbs','(u:iu) : (uVal u).natAbs=1',f'unitMagCF {S} {C} u')
unit('natAbs_of_isUnit','{u:Int} (h:iUnit u) : u.natAbs=1',f'(intUnitMagCF {S} {C} u).mp h')
unit('isUnit_eq_one_or','{u:Int} (h:iUnit u) : u=1∨u=-1',f'intUnitSignCF {S} {C} h')
unit('isUnit_ne_iff_eq_neg','{u v:Int} (hu:iUnit u) (hv:iUnit v) : u≠v↔u=-v',f'twoUnitsNeCF {S} {C} hu hv')
unit('isUnit_eq_or_eq_neg','{u v:Int} (hu:iUnit u) (hv:iUnit v) : u=v∨u=-v',f'twoUnitsOrCF {S} {C} hu hv')
unit('isUnit_iff','{u:Int} : iUnit u↔u=1∨u=-1',f'signUnitCF {S} {C} u')
unit('isUnit_iff_natAbs_eq','{u:Int} : iUnit u↔u.natAbs=1',f'intUnitMagCF {S} {C} u')
unit('ofNat_isUnit','{n:Nat} : iUnit (Int.ofNat n)↔znatUnit n',f'unitOfNatCF {S} {C} n')
unit('isUnit_mul_self','{u:Int} (h:iUnit u) : u*u=1',f'intUnitMulSelfCF {S} {C} h')
unit('isUnit_add_isUnit_eq_isUnit_add_isUnit','{a b c d:Int} (ha:iUnit a) (hb:iUnit b) (hc:iUnit c) (hd:iUnit d) : a+b=c+d↔(a=c∧b=d)∨(a=d∧b=c)',f'unitAddPermutationCF {S} {C} ha hb hc hd')
unit('units_eq_one_or','(u:iu) : u=uOne∨u=uNegOne',f'unitsOneOrCF {S} {C} u')
unit('units_ne_iff_eq_neg','{u v:iu} : u≠v↔u=uNeg v',f'unitsNeNegCF {S} {C} u v')
unit('abs_negOnePow','(n:Int) : iAbs (uVal (negPow n))=1',f'negPowAbsValCF {S} {C} n')
H='Replay_parity_auto_b08834f2b77d044a.exportedNegative';id='parity_auto_b08834f2b77d044a'
def par(src,ty,helper,extra='',secondary=[]):
 row(src,id,ty,f'{helper} {H}'+(' '+extra if extra else ''))
 rows[-1]['secondary']=secondary
A=['modeq_auto_89db5769f79d04b3'];B=['modeq_auto_de20b5d64ca96707'];M=['modeq_auto_cf5130c66e05c95b']
par('negOnePow_def','(n:Int) : negPow n=uZPow uNegOne n','negPowDefCF','n')
par('negOnePow_add','(n₁ n₂:Int) : negPow (n₁+n₂)=uMul (negPow n₁) (negPow n₂)','negPowAddCF','n₁ n₂',A)
par('negOnePow_zero',': negPow 0=uOne','negPowZeroCF')
par('negOnePow_one',': negPow 1=uNegOne','negPowOneCF')
par('negOnePow_succ','(n:Int) : negPow (n+1)=uNeg (negPow n)','negPowSuccCF','n',A)
par('negOnePow_even','(n:Int) (hn:Even n) : negPow n=uOne','negPowEvenCF','n hn',B)
par('negOnePow_two_mul','(n:Int) : negPow (2*n)=uOne','negPowTwoMulCF','n',B)
par('negOnePow_odd','(n:Int) (hn:iOdd n) : negPow n=uNegOne','negPowOddCF','n hn',B)
par('negOnePow_two_mul_add_one','(n:Int) : negPow (2*n+1)=uNegOne','negPowOddFormCF','n',B)
par('negOnePow_eq_one_iff','(n:Int) : negPow n=uOne↔Even n','negPowEqOneCF','n',B)
par('negOnePow_eq_neg_one_iff','(n:Int) : negPow n=uNegOne↔iOdd n','negPowEqNegOneCF','n',B)
par('negOnePow_neg','(n:Int) : negPow (-n)=negPow n','negPowNegCF','n',B)
par('negOnePow_abs','(n:Int) : negPow (iAbs n)=negPow n','negPowAbsCF','n',B)
par('negOnePow_sub','(a b:Int) : negPow (a-b)=uMul (negPow a) (negPow b)','negPowSubCF','a b',A+B)
par('negOnePow_eq_iff','(a b:Int) : negPow a=negPow b↔Even (a-b)','negPowEqIffCF','a b',A+B)
par('negOnePow_mul_self','(n:Int) : negPow (n*n)=negPow n','negPowMulSelfCF','n',M)
par('coe_negOnePow_natCast','(n:Nat) : uVal (negPow (Int.ofNat n))=Int.pow (-1) n','negPowNatCastCF','n')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntNegPowPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntNegPowPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntNegPowSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'ParityReplay_b08834f2b77d044a')+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntNegPowPort\nopen Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt\n'+r['theorem']+'\nend Peanlib.IntNegPowPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntNegPowSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
