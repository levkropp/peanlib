import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-dropright-exact.json')[0],X='Peanlib.ListDropRightExtra.',M='Peanlib.ListMap2Exact.',rows=[];
function add(name,binders,host,normalizedType=null,ns=X){rows.push({...p,name,binders,host:ns+host,normalizedType,dropRightExactSupport:true,revzipExactSupport:true,dropRightExtraSupport:true,map2ExactSupport:true})}
add('List.rtake_concat_succ',['α','l','n','x'],'rtakeConcat certificate l n x');
add('List.rdrop_eq_reverse_drop_reverse',['α','l','n'],'rdReverse certificate l n');
add('List.rtake_eq_reverse_take_reverse',['α','l','n'],'rtReverse certificate l n');
add('List.map₂Left_eq_zipWith',['α','β','γ','f','as','bs','h'],'left certificate f as bs h',null,M);
add('List.map₂Right_eq_zipWith',['α','β','γ','f','as','bs','h'],'right certificate f as bs h',null,M);
add('Multiset.Nat.card_antidiagonal',['n'],'antiCard certificate n','∀ n:Nat,(List.Nat.antidiagonal n).length=n+1');
add('Multiset.Nat.mem_antidiagonal',['n','x'],'antiMember certificate','∀ {n:Nat} {x:Nat×Nat}, x∈List.Nat.antidiagonal n ↔ x.1+x.2=n');
add('Multiset.Nat.nodup_antidiagonal',['n'],'antiNodup certificate n','∀ n:Nat,(List.Nat.antidiagonal n).Nodup');
const previous=json('.work/fin-functions/plans-dropright-exact.json').map(x=>({...x,revzipExactSupport:true,dropRightExtraSupport:true,map2ExactSupport:true}));
save('.work/fin-functions/plans-dropright-extra.json',pretty([...rows,...previous]));
