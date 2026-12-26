import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleSnocInjective.';
function add(name,binders,host,normalizedType){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,tupleConsSupport:true,tupleInsertSupport:true,tuplePartitionSupport:true,tupleSnocInjectiveSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true})}
const b='∀ {n:Nat} {α:Type u} {x0:α} {x:Fin n→α}, ',i='Function.Injective (@Fin.snoc n (fun _=>α) x x0)',h='(¬∃ i,x i=x0)';
add('snoc_injective_of_injective',['n','α','x0','x','hx','h0'],'snocInjective certificate x0 x hx h0',b+'Function.Injective x→'+h+'→'+i);
add('snoc_injective_iff',['n','α','x0','x'],'snocInjectiveIff certificate x0 x',b+i+'↔Function.Injective x ∧ '+h);
save('.work/fin-functions/plans-snoc-injective.json',pretty(rows));
