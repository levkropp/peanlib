import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleInjective.',C='Peanlib.FinTupleCons.',I='Peanlib.FinTupleIndex.';
function add(name,binders,host,normalizedType){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,tupleConsSupport:true,tupleInsertSupport:true,tuplePartitionSupport:true,tupleInjectiveSupport:true,normalizedOnly:true,polymorphic:true})}
add('append_injective_iff',['m','n','α','f','g'],'appendInjective certificate f g','∀ {m n:Nat} {α:Sort u} {f:Fin m→α} {g:Fin n→α}, Function.Injective ('+I+'appendCF f g) ↔ Function.Injective f ∧ Function.Injective g ∧ ∀ i j,f i≠g j');
const b='∀ {n:Nat} {α:Type u} {x0:α} {x:Fin n→α}, ',i='Function.Injective (@'+C+'consCF n (fun _=>α) x0 x)',h='(¬∃ i,x i=x0)';
add('cons_injective_of_injective',['n','α','x0','x','h0','hx'],'consInjective certificate x0 x h0 hx',b+h+'→Function.Injective x→'+i);
add('cons_injective_iff',['n','α','x0','x'],'consInjectiveIff certificate x0 x',b+i+'↔'+h+' ∧ Function.Injective x');
save('.work/fin-functions/plans-tuple-injective.json',pretty(rows));
