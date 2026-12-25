import json,pathlib
w=pathlib.Path('int-modeq-completion');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src.replace('.','_'),id=id,theorem=f'theorem {src.replace(chr(46),chr(95))} {ty} :=\n  {proof}',secondary=[]))
D='Replay_modeq_auto_0c884883ada34103.exportedNegative';DI='modeq_auto_0c884883ada34103'
M='Replay_modeq_auto_cf5130c66e05c95b.exportedNegative';MI='modeq_auto_cf5130c66e05c95b'
S='Replay_divext_auto_8023228f2c6e6f69.exportedNegative';SI='divext_auto_8023228f2c6e6f69'
C='Replay_zxgcd_auto_458331cfd9516096.exportedNegative';CI='zxgcd_auto_458331cfd9516096'
row('modEq_iff_add_fac',DI,'{a b n:Int} : Int.ModEq n a b ↔ ∃ t:Int,b=a+n*t',f'modEqAddCF {D}')
row('ModEq.pow',MI,'{n a b:Int} (m:Nat) (h:Int.ModEq n a b) : Int.ModEq n (Int.pow a m) (Int.pow b m)',f'modPowCF {M} {S} m h');rows[-1]['secondary']=[SI]
row('gcd_a_modEq',CI,'(a b:Nat) : Int.ModEq (Int.ofNat b) (Int.ofNat a*Nat.gcdA a b) (Int.ofNat (Nat.gcd a b))',f'gcdModCF {C} {D} a b');rows[-1]['secondary']=[DI]
row('mod_coprime',CI,'{a b:Nat} (hab:Nat.gcd a b=1) : ∃ y:Int,Int.ModEq (Int.ofNat b) (Int.ofNat a*y) 1',f'coprimeModCF {C} {D} hab');rows[-1]['secondary']=[DI]
row('existsUnique_equiv',SI,'(a:Int) {b:Int} (hb:0<b) : ∃ z:Int,0≤z ∧ z<b ∧ Int.ModEq b z a',f'representativeIntCF {S} a hb')
row('existsUnique_equiv_nat',SI,'(a:Int) {b:Int} (hb:0<b) : ∃ z:Nat,Int.ofNat z<b ∧ Int.ModEq b (Int.ofNat z) a',f'representativeCF {S} a hb')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntModEqCompletionPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntModEqCompletionPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntModEqCompletionPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntModEqCompletionSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'ExtReplay_8023228f2c6e6f69' if id.startswith('divext') else 'ModeqReplay_'+id.split('_')[-1])+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntModEqCompletionPort\nopen Peanlib.IntModEqCompletion\n'+r['theorem']+'\nend Peanlib.IntModEqCompletionPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntModEqCompletionSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
