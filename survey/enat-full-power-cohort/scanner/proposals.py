import json,pathlib
w=pathlib.Path('enat-pow-next');root=w/'host'
rows=[]
def row(src,id,ty,proof,extra=[]):
 a=src
 rows.append(dict(source='ENat.'+src,alias=a,id=id,theorem=f'theorem {a} {ty} :=\n  {proof}',secondary=extra))
p='ENatPowReplay_power_pos.exportedNegative'
m='ENatPowReplay_power_mono_exponent.exportedNegative'
r='ENatPowReplay_'
row('epow_right_mono','power_mono_exponent','{x:ENat} (h:x≠ezero) : ∀ {y z:ENat},y≤z→epow x y≤epow x z',f'ePowRightMono {m} h')
row('one_le_epow','power_pos','{x y:ENat} (h:x≠ezero) : eone≤epow x y',f'ePowOneLe {p} h')
row('epow_pos','power_pos','{x y:ENat} (h:x≠ezero) : ezero<epow x y',f'ePowPos {p} h')
row('epow_left_mono','power_mono_base','{y:ENat} : ∀ {x z:ENat},x≤z→epow x y≤epow z y',f'ePowLeftMono {r}power_mono_base.exportedNegative {p}',['power_pos'])
row('epow_eq_zero_iff','power_pos','{x y:ENat} : epow x y=ezero ↔ x=ezero ∧ y≠ezero',f'ePowEqZero {p} x y')
row('epow_eq_one_iff','power_mono_exponent','{x y:ENat} : epow x y=eone ↔ x=eone ∨ y=ezero',f'ePowEqOne {m} x y')
row('epow_add','power_add_exponents','{x y z:ENat} : epow x (y+z)=emul (epow x y) (epow x z)',f'eAddPow {r}power_add_exponents.exportedNegative {p} x y z',['power_pos'])
row('mul_epow','power_mul_bases','{x y z:ENat} : epow (emul x y) z=emul (epow x z) (epow y z)',f'eMulPow {r}power_mul_bases.exportedNegative {p} x y z',['power_pos'])
row('epow_mul','power_mul_exponents','{x y z:ENat} : epow x (emul y z)=epow (epow x y) z',f'ePowMul {r}power_mul_exponents.exportedNegative {m} x y z',['power_mono_exponent'])
row('epow_def','power_total','{x y:ENat} : epow x y=ePowDefRhs x y','ePowDef Peanlib.ENatPowChecked.power_total.exportedNegative x y')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];suf=a
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.ENatPowPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.ENatPowPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 imports=['ENatPowReplay_'+i for i in [id]+r['secondary'] if i!='power_total']
 f=root/f'ENatPowPort_{a}.lean'
 f.write_text('import ENatPowSupport\n'+'\n'.join('import '+i for i in imports)+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.ENatPowPort\nopen Peanlib.ENatPow Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete\n'+r['theorem']+'\nend Peanlib.ENatPowPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
