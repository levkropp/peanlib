import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleCons.',R='Peanlib.FinTupleReverse.';
const b='∀ {n:Nat} {α:Fin (n+1)→Sort u} (x:α ('+P+'zeroAt n)) (p:∀ i:Fin n,α i.succ)',b2='∀ {n:Nat} {α:Fin (n+2)→Sort u} (x:α ('+P+'zeroAt (n+1))) (p:∀ i:Fin (n+1),α i.succ)';
function add(name,binders,host,normalizedType,rev=false){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:(rev?R:P)+host,tupleIndexSupport:true,tupleConsSupport:true,tupleInsertSupport:true,tupleReverseSupport:true,rawFirst:false,normalizedOnly:true,polymorphic:true})}
add('cons_succ',['n','α','x','p','i'],'consSucc certificate x p i',b+' (i:Fin n), '+P+'consCF x p i.succ=p i');
add('cons_zero',['n','α','x','p'],'consZero certificate x p',b+', '+P+'consCF x p ('+P+'zeroAt n)=x');
add('cons_one',['n','α','x','p'],'consOne certificate x p',b2+', '+P+'consCF x p ('+P+'zeroAt n).succ=p ('+P+'zeroAt n)');
add('cons_last',['n','α','x','p'],'consLast certificate x p',b2+', '+P+'consCF x p (Fin.last (n+1))=p (Fin.last n)');
add('cons_rev',['α','n','a','f','i'],'consReverse certificate a f i','∀ {α:Sort u} {n:Nat} (a:α) (f:Fin n→α) (i:Fin (n+1)), @'+P+'consCF n (fun _=>α) a f i.rev=@Fin.snoc n (fun _=>α) (f∘Fin.rev) a i',true);
add('snoc_rev',['α','n','a','f','i'],'snocReverse certificate a f i','∀ {α:Sort u} {n:Nat} (a:α) (f:Fin n→α) (i:Fin (n+1)), @Fin.snoc n (fun _=>α) f a i.rev=@'+P+'consCF n (fun _=>α) a (f∘Fin.rev) i',true);
save('.work/fin-functions/plans-tuple-cons.json',pretty(rows));
