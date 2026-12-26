import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-alist-union-exact.json')[0],P='Peanlib.AListPermExact.',rows=[],base='∀ {α:Type u} {β:α→Type v} [DecidableEq α] ';
function add(name,binders,host,type=null){rows.push({...p,name,binders,host:P+host,normalizedType:type===null?null:base+type,aListPermExactSupport:true})}
add('AList.mem_replace',['α','β','inst','a','b','v','s'],'replaceMem certificate a b v s.entries','{a b:α} {v:β a} {s:AList β}, b∈(List.kreplace a v s.entries).keys ↔ b∈s.entries.keys');
add('AList.perm_replace',['α','β','inst','a','v','s','t','h'],'replacePerm certificate a v h s.nodupKeys','{a:α} {v:β a} {s t:AList β}, s.entries.Perm t.entries → (List.kreplace a v s.entries).Perm (List.kreplace a v t.entries)');
add('AList.perm_erase',['α','β','inst','a','s','t','h'],'erasePerm certificate a h s.nodupKeys','{a:α} {s t:AList β}, s.entries.Perm t.entries → (List.kerase a s.entries).Perm (List.kerase a t.entries)');
add('AList.perm_insert',['α','β','inst','a','v','s','t','h'],'insertPerm certificate a v h s.nodupKeys','{a:α} {v:β a} {s t:AList β}, s.entries.Perm t.entries → (List.kinsert a v s.entries).Perm (List.kinsert a v t.entries)');
add('AList.perm_union',['α','β','inst','l','t','r','s','h1','h2'],'unionPermAny certificate h1 h2 r.nodupKeys','{l t r s:AList β}, l.entries.Perm t.entries → r.entries.Perm s.entries → (List.kunion l.entries r.entries).Perm (List.kunion t.entries s.entries)');
add('List.Perm.kreplace',['α','β','inst','a','v','l','r','nd','h'],'replacePerm certificate a v h nd');
add('List.Perm.kerase',['α','β','inst','a','l','r','nd','h'],'erasePerm certificate a h nd');
add('List.Perm.kinsert',['α','β','inst','a','v','l','r','nd','h'],'insertPerm certificate a v h nd');
add('List.Perm.kunion_left',['α','β','inst','l','r','s','nd','h'],'unionRightPerm certificate l h nd');
add('List.Perm.kunion',['α','β','inst','l','t','r','s','nd','h1','h2'],'unionPermAny certificate h1 h2 nd');
save('.work/fin-functions/plans-alist-perm-exact.json',pretty(rows));
