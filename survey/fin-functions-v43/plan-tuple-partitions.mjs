import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTuplePartitions.',C='Peanlib.FinTupleCons.';
function add(name,binders,host,normalizedType=null){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,tupleConsSupport:true,tupleInsertSupport:true,tuplePartitionSupport:true,normalizedOnly:!!normalizedType,polymorphic:name==='cons_left_injective'||name==='snoc_right_injective'})}
add('forall_fin_add',['m','n','P'],'forallAdd certificate P');
add('forall_iff_castSucc',['n','P'],'forallLast certificate P');
add('exists_iff_castSucc',['n','P'],'existsLast certificate P');
add('forall_iff_succAbove',['n','P','p'],'forallHole certificate P p');
add('exists_iff_succAbove',['n','P','p'],'existsHole certificate P p');
add('eq_self_or_eq_succAbove',['n','p','i'],'holePartition certificate p i');
add('cons_left_injective',['n','α','x'],'consLeft certificate x','∀ {n:Nat} {α:Fin (n+1)→Sort u} (x:∀ i:Fin n,α i.succ), Function.Injective (fun a=>'+C+'consCF a x)');
add('snoc_right_injective',['n','α','x'],'snocRight certificate x');
save('.work/fin-functions/plans-tuple-partitions.json',pretty(rows));
