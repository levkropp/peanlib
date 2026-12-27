import pathlib,json
W=pathlib.Path('.work');N=W/'bernoulli-native';D=W/'faulhaber-formal';ns='FaulhaberFixedBernoulliExact'
p=json.loads((D/'faulhaber-dag-plan.json').read_text());formal=p['faulhaber_complete_fixed_bernoulli_both']['formal']
pairs=[("bernoulli'_zero", 'exactP0'), ("bernoulli'_one", 'exactP1'), ("bernoulli'_two", 'exactP2'), ("bernoulli'_three", 'exactP3'), ("bernoulli'_four", 'exactP4'), ('bernoulli_zero', 'exactS0'), ('bernoulli_one', 'exactS1'), ('bernoulli_two', 'exactS2')]
old=(N/'BernNativeFresh.lean').read_text().replace('import BernNativeExact','import '+ns)
start=old.index('  let pairs :=');stop=old.index('\n  for (source,proof)',start)
old=old[:start]+'  let pairs := #['+','.join(f'(`{s},`Peanlib.{ns}.{t})' for s,t in pairs)+']'+old[stop:]
start=old.index('    let needs :=');stop=old.index('\n    for need',start);needs=[]
for k,v in p.items():
 needs.extend([v['module']+'.paProof',v['module']+'.target'])
 if v['formal']:needs.append('Peanlib.'+v['formal']+'.fullDerivation')
needs += ['Peanlib.'+formal+'.exportedNegative','BernRatPriorReplay.verified','BernRatPriorReplay.target','BernRatPriorReplay.certificate','BernRatPriorReplay.arithmetic','RatCFPriorReplay.verified','RatCFPriorReplay.target','RatCFPriorReplay.certificate','RatCFPriorReplay.arithmetic']
old=old[:start]+'    let common := #['+',\n      '.join('`'+k for k in needs)+']\n    let needs := if source == `bernoulli\'_eq_zero_of_odd then common else common ++ #[`BernPowPriorReplay.verified,`BernPowPriorReplay.target,`BernPowPriorReplay.certificate,`BernPowPriorReplay.exportedNegative]'+old[stop:]
old=old[:old.index('#print axioms Peanlib.BernNativeExact')]+''.join(f'#print axioms Peanlib.{ns}.{t}\n' for _,t in pairs)
old=old.replace('components 28','components '+str(len(p)))
(N/(ns+'Fresh.lean')).write_text(old)
print(ns,len(p))
