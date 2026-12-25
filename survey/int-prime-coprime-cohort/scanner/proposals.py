import json,pathlib
w=pathlib.Path('int-prime-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src.replace('.','_').replace(chr(39),'_prime'),id=id,theorem=f'theorem {src.replace(chr(46),chr(95)).replace(chr(39),'_prime')} {ty} :=\n  {proof}',secondary=[]))
C='Replay_zxgcd_auto_458331cfd9516096.exportedNegative';CI='zxgcd_auto_458331cfd9516096'
S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';SI='divext_auto_8023228f2c6e6f69'
H='Replay_parity_auto_b08834f2b77d044a.exportedNegative';HI='parity_auto_b08834f2b77d044a'
def signed(src,ty,proof):
 row(src,CI,ty,proof);rows[-1]['secondary']=[SI]
signed('Prime.dvd_mul','{m n:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣m*n) : p∣m.natAbs∨p∣n.natAbs',f'primeDvdMulSignedCF {S} {C} hp h')
signed("Prime.dvd_mul'",'{m n:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣m*n) : Int.ofNat p∣m∨Int.ofNat p∣n',f'primeDvdMulSignedCastCF {S} {C} hp h')
signed('Prime.dvd_pow','{n:Int} {k p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣Int.pow n k) : p∣n.natAbs',f'primeDvdPowSignedCF {S} {C} hp h')
signed("Prime.dvd_pow'",'{n:Int} {k p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣Int.pow n k) : Int.ofNat p∣n',f'primeDvdPowSignedCastCF {S} {C} hp h')
signed('prime_two_or_dvd_of_dvd_two_mul_pow_self_two','{m:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣2*Int.pow m 2) : p=2∨p∣m.natAbs',f'primeTwoOrCF {S} {C} hp h')
row('isCoprime_iff_nat_coprime',CI,'{a b:Int} : icoprimeX a b↔Nat.gcd a.natAbs b.natAbs=1',f'coprimeGcdSignedCF {C} a b')
signed('prime_iff_natAbs_prime','{k:Int} : iPrime k↔znatPrime k.natAbs',f'intPrimeIffCF {S} {C} k')
signed('exists_prime_and_dvd','{n:Int} (hn:n.natAbs≠1) : ∃ p:Int,iPrime p∧p∣n',f'existsPrimeSignedCF {S} {C} hn')
signed('gcd_ne_one_iff_gcd_mul_right_ne_one','{a:Int} {m n:Nat} : Int.gcd a (Int.ofNat m*Int.ofNat n)≠1↔Int.gcd a (Int.ofNat m)≠1∨Int.gcd a (Int.ofNat n)≠1',f'gcdNeOneMulCF {S} {C}')
for direction in ['left','right']:
 id='nat_coprime_two_'+direction
 p,q=('2','m.natAbs') if direction=='left' else ('m.natAbs','2')
 lhs='2 m' if direction=='left' else 'm 2'
 row('isCoprime_two_'+direction,id,f'{{m:Int}} : icoprimeX {lhs}↔iOdd m',f'(coprimeGcdSignedCF {C} _ _).trans (((nBiIff (nCoprimeIff {p} {q}) (negOddRemainderCF m.natAbs)).mp (IntPrimeReplay_{id}.exportedNegative m.natAbs)).trans ((natOddModCF m.natAbs).symm.trans (oddAbsCF {H} m)))')
 rows[-1]['secondary']=[CI,HI]
for r0 in rows:
 if r0["source"].startswith("Int.prime_two_or_dvd"): r0["source"]=r0["source"][4:]
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntPrimePort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntPrimePort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntPrimeSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'IntPrimeReplay_'+id)+'\nimport ParityReplay_b08834f2b77d044a\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntPrimePort\nopen Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare\n'+r['theorem']+'\nend Peanlib.IntPrimePort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntPrimeSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
