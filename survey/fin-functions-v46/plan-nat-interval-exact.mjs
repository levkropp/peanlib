import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-fin-interval-card.json')[0],P='Peanlib.NatIntervalExact.',rows=[];
for(const [kind,a,k] of [['Icc','a','b+1-a'],['Ico','a','b-a'],['Ioc','a+1','b-a'],['Ioo','a+1','b-a-1'],['Iic','0','b+1'],['Iio','0','b']]){
 const binders=kind.startsWith('Ii')?['b']:['a','b'];
 rows.push({...p,name:'Nat.card_'+kind,binders,normalizedType:'∀ '+binders.join(' ')+':Nat,(List.range\' ('+a+') ('+k+')).length='+k,host:P+'len certificate ('+a+') ('+k+')',natIntervalExactSupport:true});}
rows.push({...p,name:'Nat.card_uIcc',binders:['a','b'],normalizedType:'∀ a b:Nat,(List.range\' (Nat.min a b) (Nat.max a b+1-Nat.min a b)).length=((b:Int)-(a:Int)).natAbs+1',host:P+'unorderedCard certificate a b',natIntervalExactSupport:true});
save('.work/fin-functions/plans-nat-interval-exact.json',pretty(rows));