import {json} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinSuccPredExact.';
function add(name,binders,host){rows.push({...p,name:'Fin.'+name,binders,normalizedType:null,host:P+host,tupleIndexSupport:true,tupleConsSupport:true,tupleInsertSupport:true,tuplePartitionSupport:true,finSuccPredSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:false})}
add('eq_castSucc_of_ne_last',['n','x','h'],'castSuccOfNe certificate x h');
add("forall_fin_succ'",['n','P'],'forallSucc certificate P');
add('eq_castSucc_or_eq_last',['n','i'],'castSuccOrLast certificate i');
add("exists_fin_succ'",['n','P'],'existsSucc certificate P');
saveCompactPlan('.work/fin-functions/plans-fin-succpred-exact.json',rows);