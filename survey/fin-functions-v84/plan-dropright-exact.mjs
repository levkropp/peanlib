import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-take-boundary-exact.json')[0],P='Peanlib.ListDropRightExact.',rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,host:P+host,dropRightExactSupport:true})}
add('rdrop_zero',['α','l'],'rdropZero certificate l');
add('rtake_zero',['α','l'],'rtakeZero certificate l');
add('rdrop_append_length',['α','l','r'],'rdropAppend certificate l r');
add('rdrop_append_of_le_length',['α','l','r','k','hk'],'rdropAppendLe certificate l r k hk');
add('rdrop_add',['α','l','i','j'],'rdropAdd certificate l i j');
add('rdrop_append_length_add',['α','l','r','k'],'rdropAppendAdd certificate l r k');
add('rdrop_concat_succ',['α','l','n','x'],'rdropConcat certificate l n x');
save('.work/fin-functions/plans-dropright-exact.json',pretty(rows));
