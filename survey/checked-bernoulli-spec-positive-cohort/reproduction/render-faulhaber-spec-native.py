import pathlib,json,sys
W=pathlib.Path('.work');N=W/'bernoulli-native';D=W/'faulhaber-formal'
mode=sys.argv[1];pos=mode=='positive';p=json.loads((D/'faulhaber-dag-plan.json').read_text())
term='faulhaber_complete_spec_'+mode;formal=p[term]['formal'];ns='FaulhaberSpec'+mode.capitalize()+'Exact'
pairs=[("bernoulli'_spec",'spec','cleanSpecPrime n=rnat 1','exactPositive'),("bernoulli'_spec'",'anti','cleanAntiPrime n=rnat 1','exactAntiPositive')] if pos else [("bernoulli_spec'",'exact','cleanAntiSigned n=cleanAntiSignedTarget n','exactAntiSigned')]
text=f"""import FaulhaberBernSpecSupport
import {formal}
import Lean.Util.CollectAxioms
namespace Peanlib.{ns}
open Peanlib.BernGraph Peanlib.BernInterpret Peanlib.FaulhaberBernSpecSupport Peanlib.RatCoreBridge Peanlib.FaulhaberGraph
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert {'PositiveSpecCert' if pos else 'SignedSpecCert'} := Peanlib.{formal}.exportedNegative
"""
for src,th,typ,body in pairs:text+=f'theorem {th} : ∀ n:Nat,{typ} := fun n=>{body} (nleft checked) (nright checked) n\n'
text+=f'end Peanlib.{ns}\nopen Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n'
text+='  let pairs := #['+','.join(f'(`{s},`Peanlib.{ns}.{t})' for s,t,_,_ in pairs)+']\n'
text+='''  for (source,proof) in pairs do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
'''
text+=f'#print axioms Peanlib.{ns}.checked\n'+''.join(f'#print axioms Peanlib.{ns}.{t}\n' for _,t,_,_ in pairs)
(N/(ns+'.lean')).write_text(text)
old=(N/'BernNativeFresh.lean').read_text().replace('import BernNativeExact','import '+ns)
start=old.index('  let pairs :=');stop=old.index('\n  for (source,proof)',start)
old=old[:start]+'  let pairs := #['+','.join(f'(`{s},`Peanlib.{ns}.{t})' for s,t,_,_ in pairs)+']'+old[stop:]
start=old.index('    let needs :=');stop=old.index('\n    for need',start);needs=[]
for k,v in p.items():
 needs.extend([v['module']+'.paProof',v['module']+'.target'])
 if v['formal']:needs.append('Peanlib.'+v['formal']+'.fullDerivation')
needs += ['Peanlib.'+formal+'.exportedNegative','BernRatPriorReplay.verified','BernRatPriorReplay.target','BernRatPriorReplay.certificate','BernRatPriorReplay.arithmetic','RatCFPriorReplay.verified','RatCFPriorReplay.target','RatCFPriorReplay.certificate','RatCFPriorReplay.arithmetic']
if not pos:needs+=['BernPowPriorReplay.verified','BernPowPriorReplay.target','BernPowPriorReplay.certificate','BernPowPriorReplay.exportedNegative']
old=old[:start]+'    let needs := #['+',\n      '.join('`'+k for k in needs)+']'+old[stop:]
old=old[:old.index('#print axioms Peanlib.BernNativeExact')]+''.join(f'#print axioms Peanlib.{ns}.{t}\n' for _,t,_,_ in pairs)
old=old.replace('      for (s,_) in pairs do','      if n == `bernoulli\'_spec || n == `bernoulli\'_spec\' || n == `bernoulli_spec\' then throwError "original spec source occurs transitively {n}"\n      for (s,_) in pairs do').replace('components 28','components '+str(len(p)))
(N/(ns+'Fresh.lean')).write_text(old)
print(ns,len(p))
