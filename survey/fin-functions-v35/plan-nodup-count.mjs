import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-listbool.json')[0],rows=[],P='Peanlib.ListNodupCount.';
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:P+host,nodupCountSupport:true,rawFirst:true,polymorphic:true})}
add('nodup_iff_count_le_one',['α','d','law','l'],'nodupIff certificate l');
add('nodup_iff_count_eq_one',['α','l','d','law'],'nodupOne certificate l');
add('count_eq_one_of_mem',['α','d','law','a','l','h','ha'],'oneOfMem certificate l a h ha');
add('get_bijective_iff',['α','l','d','law'],'getBijective certificate l');
add('getElem_bijective_iff',['α','l','d','law'],'getBijective certificate l');
rows[rows.length-1].normalizedOnly=true; rows[rows.length-1].rawFirst=false; rows[rows.length-1].normalizedType='∀ {α:Type u} {l:List α} [d:BEq α] [law:LawfulBEq α], Function.Bijective l.get ↔ ∀ a,l.count a=1';
save('.work/fin-functions/plans-nodup-count.json',pretty(rows));
