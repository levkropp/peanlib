import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-takewhile-exact.json')[0],P='Peanlib.RightWhileExact.',rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,host:P+host,rightWhileExactSupport:true})}
add('rdropWhile_eq_nil_iff',['α','p','l'],'rdropNil certificate p l');
add('rtakeWhile_eq_self_iff',['α','p','l'],'rtakeSelf certificate p l');
add('rtakeWhile_idempotent',['α','p','l'],'rtakeIdem certificate p l');
add('dropWhile_idempotent',['α','p','l'],'dropIdem certificate p l');
add('rdropWhile_idempotent',['α','p','l'],'rdropIdem certificate p l');
add('rdropWhile_last_not',['α','p','l','hl'],'rdropLast certificate p l hl');
add('rdropWhile_eq_self_iff',['α','p','l'],'rdropSelf certificate p l');
save('.work/fin-functions/plans-rightwhile-exact.json',pretty(rows));
