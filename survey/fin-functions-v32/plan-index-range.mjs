import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-index-shape.json')[0],rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:'Peanlib.ListIndexRange.'+host,indexRangeSupport:true,rawFirst:true,polymorphic:true})}
add('mem_take_iff_idxOf_lt',['α','inst','lawful','a','n','l','h'],'memTakeIff certificate l a n h');
add('mem_dropLast_iff_idxOf_lt',['α','inst','lawful','l','a','h'],'memDropIff certificate l a h');
add('succ_idxOf_lt_length_of_mem_dropLast',['α','inst','lawful','l','a','h'],'dropSucc certificate l a h');
add('idxOf_getLast',['α','inst','lawful','l','h','hn'],'idxGetLast certificate l h hn');
save('.work/fin-functions/plans-index-range.json',pretty(rows));
