import pathlib,json,sys
W=pathlib.Path('.work');N=W/'bernoulli-native';D=W/'faulhaber-formal'
p=json.loads((D/'faulhaber-dag-plan.json').read_text())
mode=sys.argv[1];ispos=mode=='positive';issum=mode=='signed_sum';term='faulhaber_complete_'+mode;assert term in p
source='sum_bernoulli' if issum else 'sum_Ico_pow' if ispos else 'sum_range_pow'
ns='FaulhaberSignedSumExact' if issum else 'FaulhaberPositiveExact' if ispos else 'FaulhaberSignedExact'
sup='FaulhaberSignedSumSupport' if issum else 'FaulhaberPositiveNative' if ispos else 'FaulhaberNativeExactSupport'
cert='SignedSumCert' if issum else 'PositiveCert' if ispos else 'FaulhaberCert'
left='cleanSumSigned' if issum else 'cleanIcoL' if ispos else 'cleanFaulhaberL';right='cleanSumSignedTarget' if issum else 'cleanIcoR' if ispos else 'cleanFaulhaberR'
formal=p[term]['formal']
body='exactFromPositivePA' if ispos else 'exactFromPA'
args='n:Nat' if issum else 'n p:Nat';terms='n' if issum else 'n p';rhs='n' if issum else 'n p'
text=f'''import {sup}
import {formal}
import Lean.Util.CollectAxioms
namespace Peanlib.{ns}
open Peanlib.BernGraph Peanlib.BernInterpret Peanlib.FaulhaberGraph Peanlib.{sup}
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert {cert} := Peanlib.{formal}.exportedNegative
theorem exact : ∀ {args},{left} {terms}={right} {terms} := fun {terms}=>{body} (nleft checked) (nright checked) {rhs}
end Peanlib.{ns}
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `{source}
  let proof := `Peanlib.{ns}.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
  let .ok true := Kernel.isDefEq env {{}} raw.type saved.type | throwError "actual original type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  logInfo m!"exact original type: {{source}}"
#print axioms Peanlib.{ns}.checked
#print axioms Peanlib.{ns}.exact
'''
(N/(ns+'.lean')).write_text(text)
old=(N/'BernNativeFresh.lean').read_text()
old=old.replace('import BernNativeExact','import '+ns)
start=old.index('  let pairs :=');stop=old.index('\n  for (source,proof)',start)
old=old[:start]+f'  let pairs := #[(`{source},`Peanlib.{ns}.exact)]'+old[stop:]
start=old.index('    let needs :=');stop=old.index('\n    for need',start)
needs=[]
for k,v in p.items():
 needs += [v['module']+'.paProof',v['module']+'.target']
 if v['formal']:needs += ['Peanlib.'+v['formal']+'.fullDerivation']
needs += ['Peanlib.'+formal+'.exportedNegative','BernPowPriorReplay.verified','BernPowPriorReplay.target','BernPowPriorReplay.certificate','BernPowPriorReplay.exportedNegative','BernRatPriorReplay.verified','BernRatPriorReplay.target','BernRatPriorReplay.certificate','BernRatPriorReplay.arithmetic','RatCFPriorReplay.verified','RatCFPriorReplay.target','RatCFPriorReplay.certificate','RatCFPriorReplay.arithmetic']
old=old[:start]+'    let needs := #['+',\n      '.join('`'+k for k in needs)+']'+old[stop:]
old=old[:old.index('#print axioms Peanlib.BernNativeExact')]+f'#print axioms Peanlib.{ns}.exact\n'
old=old.replace('      for (s,_) in pairs do', '      if n == `sum_range_pow || n == `sum_Ico_pow || n == `sum_bernoulli then throwError "either Faulhaber original theorem occurs transitively {n}"\n      for (s,_) in pairs do')
old=old.replace('components 28','components '+str(len(p)))
(N/(ns+'Fresh.lean')).write_text(old)
print(ns,source,len(p))
