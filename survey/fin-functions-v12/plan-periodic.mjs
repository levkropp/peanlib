import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-natcountextra.json')[0],rows=[],ns='Peanlib.NatPeriodicCount.'
for(const name of ['filter_multiset_Ico_card_eq_of_periodic','filter_Ico_card_eq_of_periodic'])rows.push({...p,name:'Nat.'+name,binders:['n','a','p','inst','pp'],normalizedType:'∀ (n a:Nat) (p:Nat→Prop) [DecidablePred p], (∀ i,p (i+a)=p i)→'+ns+'intervalCount p n (n+a-n)=Nat.count p a',host:ns+'intervalPeriod certificate p n a pp',rawFirst:false,rawBoth:false,periodicSupport:true})
save('.work/fin-functions/plans-periodic.json',JSON.stringify(rows));console.log('planned',rows.length)
