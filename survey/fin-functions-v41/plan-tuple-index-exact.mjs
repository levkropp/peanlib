import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/tuple-index-base.json'),rows=[],P='Peanlib.FinTupleIndex.';
function add(name,binders,host,normalizedType=null){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,rawFirst:!normalizedType,normalizedOnly:!!normalizedType,polymorphic:true})}
const left='∀ {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin m), '+P+'appendCF f g (Fin.castAdd n i)=f i';
add('append_left',['m','n','α','f','g','i'],'appendLeft certificate f g i',left);
add("append_left'",['m','n','α','f','g','i'],'appendLeft certificate f g i',left);
add('append_right',['m','n','α','f','g','i'],'appendRight certificate f g i','∀ {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) (i:Fin n), '+P+'appendCF f g (Fin.natAdd m i)=g i');
add('append_rev',['α','m','n','xs','ys','i'],'appendRev certificate xs ys i','∀ {α:Sort u} {m n:Nat} (xs:Fin m→α) (ys:Fin n→α) (i:Fin (m+n)), '+P+'appendCF xs ys i.rev='+P+'appendCF (ys∘Fin.rev) (xs∘Fin.rev) (i.cast (Nat.add_comm m n))');
add('addCases_castAdd_natAdd',['m','n','γ','v','i'],'recompose certificate v i','∀ {m n:Nat} {γ:Fin (m+n)→Sort u} (v:∀ i,γ i) (i:Fin (m+n)), '+P+'addCasesCF (fun j=>v (Fin.castAdd n j)) (fun j=>v (Fin.natAdd m j)) i=v i');
add('contractNth_apply_of_eq',['n','α','j','op','g','k','h'],'contractEq certificate j op g k h');
add('contractNth_apply_of_gt',['n','α','j','op','g','k','h'],'contractGt certificate j op g k h');
add('contractNth_apply_of_ne',['n','α','j','op','g','k','h'],'contractNe certificate j op g k h');
save('.work/fin-functions/plans-tuple-index.json',pretty(rows));
