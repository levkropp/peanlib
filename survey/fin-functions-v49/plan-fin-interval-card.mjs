import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-fin-type-card-exact.json')[0],P='Peanlib.FinIntervalCard.',rows=[];
for(const [kind,rhs] of [['icc','b.val+1-a.val'],['ico','b.val-a.val'],['ioc','b.val-a.val'],['ioo','b.val-a.val-1']]){
 rows.push({...p,name:'Fin.card_I'+kind.slice(1),binders:['n','a','b'],normalizedType:'∀ {n:Nat} (a b:Fin n), ('+P+kind+' a b).length='+rhs,host:P+kind+'Card certificate a b',icoLengthSupport:true,finIntervalSupport:true});}
rows.push({...p,name:'Fin.card_uIcc',binders:['n','a','b'],normalizedType:'∀ {n:Nat} (a b:Fin n), ('+P+'unordered a b).length=((b.val:Int)-(a.val:Int)).natAbs+1',host:P+'unorderedCard certificate a b',icoLengthSupport:true,finIntervalSupport:true});
save('.work/fin-functions/plans-fin-interval-card.json',pretty(rows));