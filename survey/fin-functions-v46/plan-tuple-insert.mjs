import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleInsert.',base='∀ {n:Nat} {α:Fin (n+1)→Sort u}';
function add(name,binders,host,normalizedType=null){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,tupleInsertSupport:true,rawFirst:!normalizedType,normalizedOnly:!!normalizedType,polymorphic:true})}
add('snoc_castSucc',['n','α','x','p','i'],'snocCastSucc certificate p x i');
add('snoc_apply_zero',['n','α','x','p','inst'],'snocZero certificate p x',base+' (x:α (Fin.last n)) (p:∀ i:Fin n,α i.castSucc) [NeZero n], Fin.snoc p x ('+P+'zeroCF n).castSucc=p ('+P+'zeroCF n)');
add('snoc_last',['n','α','x','p'],'snocLast certificate p x');
add('snoc_castAdd',['m','n','α','f','a','i'],'snocCastAdd certificate f a i');
add('insertNth_apply_below',['n','α','i','j','h','x','p'],'insertBelow certificate i j h x p',base+' {i j:Fin (n+1)} (h:j<i) (x:α i) (p:∀ k:Fin n,α (i.succAbove k)), '+P+'insertCF i x p j=('+P+'belowEq i j h) ▸ p ('+P+'belowIndex i j h)');
add('insertNth_apply_above',['n','α','i','j','h','x','p'],'insertAbove certificate i j h x p',base+' {i j:Fin (n+1)} (h:i<j) (x:α i) (p:∀ k:Fin n,α (i.succAbove k)), '+P+'insertCF i x p j=('+P+'aboveEq i j h) ▸ p ('+P+'aboveIndex i j h)');
add('insertNth_apply_succAbove',['n','α','i','x','p','j'],'insertSuccAbove certificate i x p j',base+' (i:Fin (n+1)) (x:α i) (p:∀ j:Fin n,α (i.succAbove j)) (j:Fin n), '+P+'insertCF i x p (i.succAbove j)=p j');
save('.work/fin-functions/plans-tuple-insert.json',pretty(rows));
