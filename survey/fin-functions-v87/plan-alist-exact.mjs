import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sigma-key.json')[0],P='Peanlib.AListExact.',rows=[],base='∀ {α : Type u} {β : α → Type v} [DecidableEq α] ';
function add(name,binders,host,type){rows.push({...p,name:'AList.'+name,binders,host:P+host,normalizedType:base+type,aListExactSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true})}
add('lookup_eq_none',['α','β','inst','a','s'],'lookupNone certificate a s','{a:α} {s:AList β}, List.dlookup a s.entries=none ↔ a∉s.entries.keys');
add('lookup_isSome',['α','β','inst','a','s'],'lookupSome certificate a s','{a:α} {s:AList β}, (List.dlookup a s.entries).isSome=true ↔ a∈s.entries.keys');
add('mem_lookup_iff',['α','β','inst','a','b','s'],'lookupMember certificate a b s','{a:α} {b:β a} {s:AList β}, b∈List.dlookup a s.entries ↔ Sigma.mk a b∈s.entries');
add('perm_lookup',['α','β','inst','a','s','t','h'],'lookupPerm certificate a s t h','{a:α} {s t:AList β}, s.entries.Perm t.entries → List.dlookup a s.entries=List.dlookup a t.entries');
add('mem_erase',['α','β','inst','a','b','s'],'eraseMem certificate a b s.entries s.nodupKeys','{a b:α} {s:AList β}, b∈(List.kerase a s.entries).keys ↔ b≠a ∧ b∈s.entries.keys');
add('lookup_erase',['α','β','inst','a','s'],'eraseLookup certificate a s','(a:α) (s:AList β), List.dlookup a (List.kerase a s.entries)=none');
add('lookup_erase_ne',['α','β','inst','a','b','s','h'],'eraseLookupOther certificate a b s h','{a b:α} {s:AList β}, a≠b → List.dlookup a (List.kerase b s.entries)=List.dlookup a s.entries');
add('mem_insert',['α','β','inst','a','b','v','s'],'insertMem certificate a b v s','{a b:α} {v:β b} (s:AList β), a∈(List.kinsert b v s.entries).keys ↔ a=b∨a∈s.entries.keys');
add('lookup_insert',['α','β','inst','a','v','s'],'insertLookup certificate a v s','{a:α} {v:β a} (s:AList β), List.dlookup a (List.kinsert a v s.entries)=some v');
add('lookup_insert_ne',['α','β','inst','a','b','v','s','h'],'insertLookupOther certificate a b v s h','{a b:α} {v:β b} {s:AList β}, a≠b → List.dlookup a (List.kinsert b v s.entries)=List.dlookup a s.entries');
add('lookup_insert_eq_none',['α','β','inst','s','b','a','v'],'insertNone certificate a b v s','{s:AList β} {b a:α} {v:β b}, List.dlookup a (List.kinsert b v s.entries)=none ↔ a≠b ∧ List.dlookup a s.entries=none');
save('.work/fin-functions/plans-alist-exact.json',pretty(rows));
