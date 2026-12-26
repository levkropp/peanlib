import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-listbool.json')[0],rows=[],P='Peanlib.MultisetCountClean.';
function add(name,binders,normalizedType,host){rows.push({...p,name:'Multiset.'+name,binders,normalizedType,host:P+host,multisetCountSupport:true,rawFirst:false,rawBoth:false,polymorphic:true})}
add('countP_le_card',['α','p','inst','s'],'∀ {α:Type u} (p:α→Prop) [DecidablePred p] (s:Multiset α), '+P+'countCF p s≤'+P+'cardCF s','bound certificate p s');
add('card_eq_countP_add_countP',['α','p','inst','s'],'∀ {α:Type u} (p:α→Prop) [DecidablePred p] (s:Multiset α), '+P+'cardCF s='+P+'countCF p s+'+P+'countCF (fun x=>¬p x) s','partitionCF certificate p s');
add('countP_True',['α','s'],'∀ {α:Type u} {s:Multiset α}, '+P+'countCF (fun _=>True) s='+P+'cardCF s','countTrue certificate s');
add('countP_False',['α','s'],'∀ {α:Type u} {s:Multiset α}, '+P+'countCF (fun _=>False) s=0','countFalse certificate s');
add('count_le_card',['α','inst','a','s'],'∀ {α:Type u} [DecidableEq α] (a:α) (s:Multiset α), '+P+'countCF (a=·) s≤'+P+'cardCF s','elemBound certificate a s');
save('.work/fin-functions/plans-multiset-count.json',pretty(rows));
