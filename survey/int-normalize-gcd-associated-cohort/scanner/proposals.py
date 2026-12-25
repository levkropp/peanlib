import json,pathlib
w=pathlib.Path('int-normalize-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntFibReplay_'
def pin(n):return r+n+'.exportedNegative'
C='Replay_zxgcd_auto_458331cfd9516096.exportedNegative';S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';I='zxgcd_auto_458331cfd9516096'
def unit(src,ty,proof):
 row(src,I,ty,proof)
 rows[-1]['secondary']=['divext_auto_8023228f2c6e6f69']
unit('normUnit_eq','(z:Int) : normI z=(if 0≤z then uOne else uNegOne)',f'normUnitCF {S} {C} z')
unit('normalize_of_nonneg','{z:Int} (h:0≤z) : normalizeI z=z',f'normNonnegCF {S} {C} h')
unit('normalize_of_nonpos','{z:Int} (h:z≤0) : normalizeI z=-z',f'normNonposCF {S} {C} h')
unit('normalize_coe_nat','(n:Nat) : normalizeI (Int.ofNat n)=Int.ofNat n',f'normNatCF {S} {C} n')
unit('abs_eq_normalize','(z:Int) : iAbs z=normalizeI z',f'normAbsCF {S} {C} z')
unit('nonneg_of_normalize_eq_self','{z:Int} (h:normalizeI z=z) : 0≤z',f'nonnegNormCF {S} {C} h')
unit('nonneg_iff_normalize_eq_self','(z:Int) : normalizeI z=z↔0≤z',f'normIffNonnegCF {S} {C} z')
unit('eq_of_associated_of_nonneg','{a b:Int} (h:associatedI a b) (ha:0≤a) (hb:0≤b) : a=b',f'assocNonnegEqCF {S} {C} h ha hb')
unit('exists_unit_of_abs','(a:Int) : ∃ (u:Int) (_h:iUnit u),Int.ofNat a.natAbs=u*a',f'by\n    obtain ⟨u,hu,he⟩:=existsUnitAbsCF {S} {C} a\n    exact ⟨u,hu,he⟩')
unit('associated_natAbs','(k:Int) : associatedI k (Int.ofNat k.natAbs)',f'assocNatAbsCF {S} {C} k')
unit('associated_iff_natAbs','{a b:Int} : associatedI a b↔a.natAbs=b.natAbs',f'(associatedMagEqCF {S} {C} a b).symm')
unit('associated_iff','{a b:Int} : associatedI a b↔a=b∨a=-b',f'assocIffSignCF {S} {C} a b')
G='IntNormalizeReplay_gcd_total.exportedNegative';L='IntNormalizeReplay_lcm_total.exportedNegative'
row('coe_gcd','gcd_total','(i j:Int) : Int.ofNat (Int.gcd i j)=gcdN i j',f'gcdCastCF {G} i j')
row('coe_lcm','lcm_total','(i j:Int) : Int.ofNat (Int.lcm i j)=lcmN i j',f'lcmCastCF {L} i j')
row('natAbs_gcd','gcd_total','(i j:Int) : (gcdN i j).natAbs=Int.gcd i j',f'gcdAbsCF {G} i j')
row('natAbs_lcm','lcm_total','(i j:Int) : (lcmN i j).natAbs=Int.lcm i j',f'lcmAbsCF {L} i j')
row('gcd_nonneg','gcd_total','(i j:Int) : 0≤gcdN i j',f'gcdNonnegCF {G} i j')
row('lcm_nonneg','lcm_total','(i j:Int) : 0≤lcmN i j',f'lcmNonnegCF {L} i j')
row('gcd_eq_natAbs','gcd_total','{a b:Int} : Int.gcd a b=Nat.gcd a.natAbs b.natAbs',f'gcdNativeCF {G} a b')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntNormalizePort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntNormalizePort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntNormalizeSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'IntNormalizeReplay_'+id)+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntNormalizePort\nopen Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt\n'+r['theorem']+'\nend Peanlib.IntNormalizePort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntNormalizeSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
