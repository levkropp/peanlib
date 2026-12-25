import json,pathlib
w=pathlib.Path('nat-interval-count-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Nat.'+src,alias=src.replace('.','_'),id=id,theorem=f'theorem {src.replace(chr(46),chr(95))} {ty} :=\n  {proof}',secondary=[]))
D='Replay_modeq_auto_0c884883ada34103.exportedNegative';DI='modeq_auto_0c884883ada34103'
S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';SI='divext_auto_8023228f2c6e6f69'
P='IntervalRatFloorReplay.arithmetic.1';F='IntervalRatFloorReplay.arithmetic.2.1';C='IntervalRatFloorReplay.arithmetic.2.2.1'
def floor(n):return f'Rat.floor (rdiv {P} {n} (rnat r))'
def ceil(n):return f'rceil (rdiv {P} {n} (rnat r))'
for name,op in [('Ioc',floor),('Ico',ceil)]:
 tag=name.lower().capitalize()
 row(name+'_filter_modEq_card',SI,f'(a b:Nat) {{r:Nat}} (hr:0<r) (v:Nat) : Int.ofNat (nat{tag}Count a b r v)=max ({op("(iRatSub (Int.ofNat b) (Int.ofNat v))")}-{op("(iRatSub (Int.ofNat a) (Int.ofNat v))")}) 0',f'nat{tag}RatCF {S} {D} {P} {F} {C} a b hr v');rows[-1]['secondary']=[DI]
row('count_modEq_card_eq_ceil',SI,f'(b:Nat) {{r:Nat}} (hr:0<r) (v:Nat) : Int.ofNat (natRangeCount b r v)={ceil("(iRatSub (Int.ofNat b) (Int.ofNat (v%r)))")}',f'natRangeRatCF {S} {D} {P} {F} {C} b hr v');rows[-1]['secondary']=[DI]
row('count_modEq_card',SI,'(b:Nat) {r:Nat} (hr:0<r) (v:Nat) : natRangeCount b r v=b/r+if v%r<b%r then 1 else 0',f'natRangeClosedCF {S} {D} b r v hr');rows[-1]['secondary']=[DI]
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'NatIntervalCountPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.NatIntervalCountPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.NatIntervalCountPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import NatIntervalCountSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'ExtReplay_8023228f2c6e6f69' if id.startswith('divext') else 'ModeqReplay_'+id.split('_')[-1])+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.NatIntervalCountPort\nopen Peanlib.NatIntervalCount Peanlib.IntIntervalCount Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.NNRatCeilSupport\n'+r['theorem']+'\nend Peanlib.NatIntervalCountPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import NatIntervalCountSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
