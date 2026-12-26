import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-alist-exact.json')[0],P='Peanlib.AListUnionExact.',rows=[],base='∀ {α:Type u} {β:α→Type v} [DecidableEq α] ';
function add(name,binders,host,type){rows.push({...p,name:'AList.'+name,binders,host:P+host,normalizedType:base+type,aListUnionExactSupport:true})}
const st='{a:α} {s t:AList β}, ',svt='{a:α} {v:β a} {s t:AList β}, ',both='List.dlookup a (List.kunion s.entries t.entries)',left='List.dlookup a s.entries',right='List.dlookup a t.entries';
add('mem_union',['α','β','inst','a','s','t'],'unionMem certificate a s.entries t.entries s.nodupKeys t.nodupKeys',st+'a∈(List.kunion s.entries t.entries).keys ↔ a∈s.entries.keys∨a∈t.entries.keys');
add('lookup_union_left',['α','β','inst','a','s','t','h'],'unionLookupLeft certificate a s.entries t.entries s.nodupKeys t.nodupKeys h',st+'a∈s.entries.keys → '+both+'='+left);
add('lookup_union_right',['α','β','inst','a','s','t','h'],'unionLookupRight certificate a s.entries t.entries s.nodupKeys t.nodupKeys h',st+'a∉s.entries.keys → '+both+'='+right);
add('mem_lookup_union',['α','β','inst','a','v','s','t'],'unionLookupMem certificate a v s.entries t.entries s.nodupKeys t.nodupKeys',svt+'v∈'+both+' ↔ v∈'+left+'∨a∉s.entries.keys∧v∈'+right);
add('lookup_union_eq_some',['α','β','inst','a','v','s','t'],'unionLookupMem certificate a v s.entries t.entries s.nodupKeys t.nodupKeys',svt+both+'=some v ↔ '+left+'=some v∨a∉s.entries.keys∧'+right+'=some v');
add('mem_lookup_union_middle',['α','β','inst','a','v','s','m','t','h','hm'],'unionLookupMiddle certificate a v s.entries m.entries t.entries s.nodupKeys m.nodupKeys t.nodupKeys h hm','{a:α} {v:β a} {s m t:AList β}, v∈'+both+' → a∉m.entries.keys → v∈List.dlookup a (List.kunion (List.kunion s.entries m.entries) t.entries)');
add('lookup_to_alist',['α','β','inst','a','s'],'dedupLookup certificate a s','{a:α} (s:List (Sigma β)), List.dlookup a s.dedupKeys=List.dlookup a s');
add('entries_insert_of_notMem',['α','β','inst','a','v','s','h'],'insertAbsent certificate a v s h','{a:α} {v:β a} {s:AList β}, a∉s.entries.keys → List.kinsert a v s.entries=Sigma.mk a v::s.entries');
add('insert_of_notMem',['α','β','inst','a','v','s','h'],'insertAbsentRecord certificate a v s h','{a:α} {v:β a} {s:AList β} (h:a∉s.entries.keys), '+P+'insertCF Replay.exportedNegative a v s='+P+'consCF a v s h');
add('mk_cons_eq_insert',['α','β','inst','p','l','h'],'mkConsInsert certificate p l h','(p:Sigma β) (l:List (Sigma β)) (h:(p::l).NodupKeys), (⟨p::l,h⟩:AList β)='+P+'insertCF Replay.exportedNegative p.1 p.2 ('+P+'tailCF p l h)');
save('.work/fin-functions/plans-alist-union-exact.json',pretty(rows));
