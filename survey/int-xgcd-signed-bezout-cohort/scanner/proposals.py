import json,pathlib
w=pathlib.Path('int-xgcd-next');root=w/'host';rows=[]
def row(src,id,ty,proof):
 rows.append(dict(source='Int.'+src,alias=src,id=id,theorem=f'theorem {src} {ty} :=\n  {proof}',secondary=[]))
r='IntXgcdReplay_'
def pin(n):return r+n+'.exportedNegative'
row('xgcdAux_fst','gcd_remainder_step','(x y:Nat) : ∀ s t u v:Int,(Nat.xgcdAux x s t y u v).1=Nat.gcd x y',f'xgcdFirstCF {pin("gcd_remainder_step")} {pin("gcd_zero_left")} x y')
rows[-1]['source']='Nat.xgcdAux_fst';rows[-1]['secondary']=['gcd_zero_left']
row('gcd_eq_gcd_ab','zxgcd_auto_458331cfd9516096','(x y:Int) : Int.ofNat (Int.gcd x y)=x*Int.gcdA x y+y*Int.gcdB x y','signedBezoutCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative x y')
row('gcd_greatest','nat_gcd_greatest','{a b d:Int} (hp:0≤d) (ha:d∣a) (hb:d∣b) (hd:∀ e:Int,e∣a→e∣b→e∣d) : d=Int.ofNat (Int.gcd a b)',f'gcdGreatestSignedCF {pin("nat_gcd_greatest")} hp ha hb hd')
row('gcd_dvd_iff','zxgcd_auto_458331cfd9516096','{a b:Int} {n:Nat} : Int.gcd a b∣n↔∃ x y:Int,Int.ofNat n=a*x+b*y','gcdDvdLinearCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative')
row('exists_gcd_one','gcd_scale','{m n:Int} (H:0<Int.gcd m n) : ∃ a b:Int,Int.gcd a b=1 ∧ m=a*Int.ofNat (Int.gcd m n) ∧ n=b*Int.ofNat (Int.gcd m n)',f'existsGcdOneCF {pin("gcd_scale")} H')
row("exists_gcd_one_prime",'gcd_scale','{m n:Int} (H:0<Int.gcd m n) : ∃ (g:Nat) (a b:Int),0<g ∧ Int.gcd a b=1 ∧ m=a*(g:Int) ∧ n=b*(g:Int)',f'existsGcdOnePrimeCF {pin("gcd_scale")} H')
rows[-1]['source']="Int.exists_gcd_one'"
row('ne_zero_of_gcd','gcd_zero_left','{x y:Int} (hc:Int.gcd x y≠0) : x≠0∨y≠0',f'gcdNonzeroCF {pin("gcd_zero_left")} hc')
row('gcd_least_linear','zxgcd_auto_458331cfd9516096','{a b:Int} (ha:a≠0) : linearPos a b (Int.gcd a b) ∧ ∀ n:Nat,linearPos a b n→Int.gcd a b≤n','gcdLeastLinearCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative ha')
for r in rows:
 src=r['source'];a=r['alias'];id=r['id'];f=root/f'IntXgcdPort_{a}.lean'
 checks=f'''
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``{src}
  let t ← getConstInfo ``Peanlib.IntXgcdPort.{a}
  let .ok true := Kernel.isDefEq (← getEnv) {{}} s.type t.type | throwError "Type mismatch: {src}"
  let ax ← collectAxioms ``Peanlib.IntXgcdPort.{a}
  unless ax.isEmpty do throwError "Axioms in {src}: {{ax}}"
  logInfo "exact zero-axiom: {src}"
'''
 f.write_text('import IntXgcdSupport\nimport '+('ZModXgcdReplay_458331cfd9516096' if id.startswith('zxgcd') else 'IntXgcdReplay_'+id)+'\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.IntXgcdPort\nopen Peanlib.IntXgcd Peanlib.Compare\n'+r['theorem']+'\nend Peanlib.IntXgcdPort\n'+checks)
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
(w/'RawTypeAudit.lean').write_text('import IntXgcdSupport\nimport Lean.Util.CollectAxioms\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  for name in ['+','.join('`'+r['source'] for r in rows)+'] do\n    let c ← getConstInfo name\n    let mut ax : Array Name := #[]\n    for d in c.type.getUsedConstants do\n      for a in ← collectAxioms d do\n        unless ax.contains a do ax := ax.push a\n    logInfo m!"RAW_TYPE {name}: {ax}"\n')
