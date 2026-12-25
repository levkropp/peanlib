import json,pathlib
w=pathlib.Path('int-init-prime-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src.replace('.','_'),id=id,theorem=f'theorem {src.replace(chr(46),chr(95))} {ty} :=\n  {proof}',secondary=[]))
C='Replay_zxgcd_auto_458331cfd9516096.exportedNegative';CI='zxgcd_auto_458331cfd9516096'
S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';SI='divext_auto_8023228f2c6e6f69'
def prime(src,ty,proof):
 row(src,CI,ty,proof);rows[-1]['secondary']=[SI]
prime('not_prime_of_int_mul','{a b:Int} {c:Nat} (ha:a.natAbs≠1) (hb:b.natAbs≠1) (hc:a*b=Int.ofNat c) : ¬znatPrime c',f'notPrimeMulCF {S} {C} ha hb hc')
prime('succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul','{p:Nat} (p_prime:znatPrime p) {m n:Int} {k l:Nat} (hpm:Int.ofNat (Nat.pow p k)∣m) (hpn:Int.ofNat (Nat.pow p l)∣n) (hpmn:Int.ofNat (Nat.pow p (k+l+1))∣m*n) : Int.ofNat (Nat.pow p (k+1))∣m∨Int.ofNat (Nat.pow p (l+1))∣n',f'succDvdSplitCF {S} {C} p_prime hpm hpn hpmn')
prime('Prime.dvd_natAbs_of_coe_dvd_sq','{p:Nat} (hp:znatPrime p) (k:Int) (h:Int.ofNat p∣Int.pow k 2) : p∣k.natAbs',f'primeDvdPowSignedCF {S} {C} hp h')
row('natCast_div',SI,'(m n:Nat) : Int.ofNat (m/n)=Int.ofNat m/Int.ofNat n',f'(natCastDivModCF {S} m n).1')
row('natCast_mod',SI,'(m n:Nat) : Int.ofNat (m%n)=Int.ofNat m%Int.ofNat n',f'(natCastDivModCF {S} m n).2')
row('natMod_lt',SI,'{m:Int} {n:Nat} (hn:n≠0) : (m%Int.ofNat n).toNat<n',f'natModLtCF {S} hn')
row('fdiv_fdiv_eq_fdiv_mul',SI,'(m:Int) {n k:Int} (hn:0≤n) (hk:0≤k) : Int.fdiv (Int.fdiv m n) k=Int.fdiv m (n*k)',f'fdivCompCF {S} m hn hk')
row('mul_ediv_le_mul_ediv_assoc',SI,'{a:Int} (ha:0≤a) (b:Int) {c:Int} (hc:0≤c) : a*(b/c)≤(a*b)/c',f'mulEdivLeSignedCF {S} ha b hc')
row('exists_lt_and_lt_iff_not_dvd',SI,'{n:Int} (m:Int) (hn:0<n) : (∃ k:Int,n*k<m∧m<n*(k+1))↔¬n∣m',f'betweenNonDvdCF {S} m hn')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntInitPrimePort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntInitPrimePort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntInitPrimePort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntInitPrimeSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'ExtReplay_8023228f2c6e6f69' if id.startswith('divext') else 'ModeqReplay_'+id.split('_')[-1])+'\nimport Mathlib.Data.Int.DivMod\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntInitPrimePort\nopen Peanlib.IntInitPrime Peanlib.IntPrime Peanlib.ZModInt\n'+r['theorem']+'\nend Peanlib.IntInitPrimePort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntInitPrimeSupport\nimport Mathlib.Data.Int.DivMod\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
