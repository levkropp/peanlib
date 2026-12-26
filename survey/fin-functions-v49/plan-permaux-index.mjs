import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-nodup-count.json')[0],index=json('.work/fin-functions/tuple-index-base.json'),P='Peanlib.ListPermAuxIndex.',rows=[];
function add(name,binders,host,normalizedType=null){rows.push({...p,...index,name:'List.'+name,binders,normalizedType,host:P+host,tupleIndexSupport:true,permAuxIndexSupport:true,normalizedOnly:!!normalizedType,rawFirst:!normalizedType,polymorphic:true})}
const ty="∀ {α:Type u} (s:List α) (x:α) (n:Nat) (hn:n<(List.permutations'Aux x s).length), (List.permutations'Aux x s).get ⟨n,hn⟩=s.insertIdx n x";
add("get_permutations'Aux",['α','s','x','n','hn'],'auxGet certificate s x n hn');
add("getElem_permutations'Aux",['α','s','x','n','hn'],'auxGet certificate s x n hn',ty);
add("injective_permutations'Aux",['α','x'],'auxInjective certificate x');
add("nodup_permutations'Aux_iff",['α','l','x'],'auxNodupIff certificate l x');
save('.work/fin-functions/plans-permaux-index.json',pretty(rows));
