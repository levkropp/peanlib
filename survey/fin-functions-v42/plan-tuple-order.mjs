import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleOrder.',C='Peanlib.FinTupleCons.',I='Peanlib.FinTupleInsert.';
function add(name,binders,host,normalizedType){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,tupleConsSupport:true,tupleInsertSupport:true,tuplePartitionSupport:true,tupleInjectiveSupport:true,tupleOrderSupport:true,normalizedOnly:true,polymorphic:true})}
const b='∀ {n:Nat} {α:Fin (n+1)→Type u} [inst:∀ i,Preorder (α i)] ',z=C+'zeroAt n',c=C+'consCF',ins=I+'insertCF',
    t=b+'{x:α ('+z+')} {q:∀ i,α i} {p:∀ i:Fin n,α i.succ}, ',
    t2=b+'{i:Fin (n+1)} {x:α i} {p:∀ j,α (i.succAbove j)} {q:∀ j,α j}, ';
add('le_cons',['n','α','inst','x','q','p'],'leCons certificate x q p',t+'(∀ i,q i≤'+c+' x p i) ↔ q ('+z+')≤x ∧ ∀ j:Fin n,q j.succ≤p j');
add('cons_le',['n','α','inst','x','q','p'],'consLe certificate x q p',t+'(∀ i,'+c+' x p i≤q i) ↔ x≤q ('+z+') ∧ ∀ j:Fin n,p j≤q j.succ');
add('cons_le_cons',['n','α','inst','x0','y0','x','y'],'consLeCons certificate x0 y0 x y',b+'{x0 y0:α ('+z+')} {x y:∀ i:Fin n,α i.succ}, (∀ i,'+c+' x0 x i≤'+c+' y0 y i) ↔ x0≤y0 ∧ ∀ j:Fin n,x j≤y j');
add('insertNth_le_iff',['n','α','inst','i','x','p','q'],'insertLe certificate i x p q',t2+'(∀ j,'+ins+' i x p j≤q j) ↔ x≤q i ∧ ∀ j,p j≤q (i.succAbove j)');
add('le_insertNth_iff',['n','α','inst','i','x','p','q'],'leInsert certificate i x p q',t2+'(∀ j,q j≤'+ins+' i x p j) ↔ q i≤x ∧ ∀ j,q (i.succAbove j)≤p j');
save('.work/fin-functions/plans-tuple-order.json',pretty(rows));
