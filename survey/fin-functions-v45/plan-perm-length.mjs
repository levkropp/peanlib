import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sum.json')[0],rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:'Peanlib.ListPermutationLength.'+host,unitShapeSupport:true,eraseIndexSupport:true,productShapeSupport:true,permLengthSupport:true,rawFirst:true,polymorphic:true})}
add('length_permutationsAux2',['α','β','t','ts','ys','f'],'auxLength certificate t ts ys f');
add("length_permutations'Aux",['α','s','x'],'primeLength certificate s x');
add("length_foldr_permutationsAux2'",['α','t','ts','r','L','n','h'],'foldLength certificate t ts r L n h');
save('.work/fin-functions/plans-perm-length.json',pretty(rows));
