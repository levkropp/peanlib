import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleEtaExact.',C='Peanlib.FinTupleCons.';
const base='∀ {n : Nat} {α : Fin (n+1) → Sort u}';
function add(name,binders,host,normalizedType,rawFirst=false){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,tupleConsSupport:true,tupleEtaSupport:true,rawFirst,normalizedOnly:!rawFirst,polymorphic:true})}
add('tuple0_le',['α','inst','f','g'],'tupleZeroLe certificate f g','∀ {α : Fin 0 → Type u} [∀ i, Preorder (α i)] (f g : ∀ i,α i), ∀ i,f i ≤ g i');
add('cons_injective2',['n','α'],'consInjTwo certificate',''+base+', Function.Injective2 (@'+C+'consCF n α)');
rows.at(-1).host='fun x y f g h => '+P+'consInjTwo certificate h';
add('cons_inj',['n','α','x','y','f','g'],'consInjIff certificate',base+' {x y : α ('+C+'zeroAt n)} {f g : ∀ i : Fin n, α i.succ}, '+C+'consCF x f = '+C+'consCF y g ↔ x=y ∧ f=g');
add('cons_right_injective',['n','α','x'],'consInjRight certificate x',base+' (x : α ('+C+'zeroAt n)), Function.Injective ('+C+'consCF x)');
add('contractNth_apply_of_lt',['n','α','j','op','g','k','h'],'contractLt certificate j op g k h','∀ {n : Nat} {α : Sort u} (j : Fin (n+1)) (op : α → α → α) (g : Fin (n+1) → α) (k : Fin n), k.val < j.val → Fin.contractNth j op g k = g k.castSucc',true);
save('.work/fin-functions/plans-tuple-eta-exact.json',pretty(rows));
