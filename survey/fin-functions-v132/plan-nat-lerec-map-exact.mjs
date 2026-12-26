import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const p=loadPlan('.work/fin-functions/plans-nat-lerec-exact.json')[0],P='Peanlib.NatLeRecMapExact.',rows=[];
for(const name of ['injective','surjective'])rows.push({...p,name:'Nat.leRecOn_'+name,binders:['C','n','m','hnm','next','hn'],host:P+name+' certificate hnm (@next) hn',natLeRecMapSupport:true});
const compact=saveCompactPlan('.work/fin-functions/plans-nat-lerec-map-exact.json',rows);console.log(p.id,compact.expandedSHA256,rows.length);
