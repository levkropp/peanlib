import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-listshape.json')[0],rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:'Peanlib.ListIndexShape.'+host,indexShapeSupport:true,rawFirst:true,polymorphic:true})}
add('idxOf_eq_length_iff',['α','inst','lawful','a','l'],'idxEqLength certificate l a');
add('idxOf_of_notMem',['α','inst','lawful','l','a','h'],'idxAbsent certificate l a h');
add('idxOf_append_of_mem',['α','l','r','inst','lawful','a','h'],'idxAppendMem certificate l r a h');
add('idxOf_append_of_notMem',['α','l','r','inst','lawful','a','h'],'idxAppendAbsent certificate l r a h');
add('IsPrefix.idxOf_le',['α','l','r','inst','lawful','h','a'],'prefixLe certificate l r h a');
add('IsPrefix.idxOf_eq_of_mem',['α','l','r','inst','lawful','h','a','ha'],'prefixEq certificate l r h a ha');
add('IsPrefix.mem_iff_idxOf_lt_length',['α','l','r','inst','lawful','h','a'],'prefixMemIff certificate l r h a');
add('IsSuffix.idxOf_le',['α','l','r','inst','lawful','h','a'],'suffixBound certificate l r h a');
add('IsSuffix.idxOf_add_length_le',['α','l','r','inst','lawful','h','a'],'suffixAdd certificate l r h a');
save('.work/fin-functions/plans-index-shape.json',pretty(rows));
