import json,pathlib
w=pathlib.Path('int-units-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntFibReplay_'
def pin(n):return r+n+'.exportedNegative'
C='Replay_zxgcd_auto_458331cfd9516096.exportedNegative';S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';I='zxgcd_auto_458331cfd9516096'
def unit(src,ty,proof):
 row(src,I,ty,proof)
 rows[-1]['secondary']=['divext_auto_8023228f2c6e6f69']
unit('isUnit_iff_abs_eq','{x:Int} : iUnit x↔iAbs x=1',f'intUnitAbsCF {S} {C} x')
unit('isUnit_sq','{a:Int} (h:iUnit a) : Int.pow a 2=1',f'intUnitSqCF {S} {C} h')
unit('units_sq','(u:iu) : uPow u 2=uOne',f'unitSqCF {S} {C} u')
unit('units_pow_two','(u:iu) : uPow u 2=uOne',f'unitSqCF {S} {C} u')
unit('units_mul_self','(u:iu) : uMul u u=uOne',f'unitMulSelfCF {S} {C} u')
unit('units_inv_eq_self','(u:iu) : uInv u=u',f'unitInvSelfCF {S} {C} u')
unit('units_div_eq_mul','(u v:iu) : uDiv u v=uMul u v',f'unitDivMulCF {S} {C} u v')
unit('units_coe_mul_self','(u:iu) : uVal u*uVal u=1',f'unitMulSelfValCF {S} {C} u')
unit('units_pow_eq_pow_mod_two','(u:iu) (n:Nat) : uPow u n=uPow u (n%2)',f'unitPowModCF {S} {C} u n')
unit('natAbs_eq_iff_associated','{a b:Int} : a.natAbs=b.natAbs↔associatedI a b',f'associatedMagEqCF {S} {C} a b')
row('neg_one_pow_ne_zero','power_one_base','{n:Nat} : Int.pow (-1) n≠0','negOnePowNonzeroCF ENatPowReplay_power_one_base.exportedNegative n')
row('sq_eq_one_of_sq_lt_four','nat_le_sqrt','{x:Int} (h1:Int.pow x 2<4) (h2:x≠0) : Int.pow x 2=1','sqLtFourCF IntSqrtReplay_nat_le_sqrt.exportedNegative IntSqrtReplay_nat_sqrt_eq.exportedNegative h1 h2')
rows[-1]['secondary']=['nat_sqrt_eq']
row('sq_eq_one_of_sq_le_three','nat_le_sqrt','{x:Int} (h1:Int.pow x 2≤3) (h2:x≠0) : Int.pow x 2=1','sqLeThreeCF IntSqrtReplay_nat_le_sqrt.exportedNegative IntSqrtReplay_nat_sqrt_eq.exportedNegative h1 h2')
rows[-1]['secondary']=['nat_sqrt_eq']
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntUnitPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntUnitPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntUnitSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'ENatPowReplay_power_one_base' if id=='power_one_base' else 'IntSqrtReplay_nat_le_sqrt\nimport IntSqrtReplay_nat_sqrt_eq')+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntUnitPort\nopen Peanlib.IntUnit Peanlib.IntSqrt\n'+r['theorem']+'\nend Peanlib.IntUnitPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntUnitSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
