import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-listbool.json')[0],rows=[];
function add(name,host){rows.push({...p,name:'List.'+name,binders:['α','l'],normalizedType:null,host:'Peanlib.ListOptionShape.'+host,optionShapeSupport:true,rawFirst:true,polymorphic:true})}
add('length_eq_reduceOption_length_add_filter_none','optionPartition certificate l');
add('reduceOption_length_le','reduceBound certificate l');
add('reduceOption_length_eq_iff','reduceEq certificate l');
add('reduceOption_length_lt_iff','reduceLt certificate l');
save('.work/fin-functions/plans-option-shape.json',pretty(rows));
