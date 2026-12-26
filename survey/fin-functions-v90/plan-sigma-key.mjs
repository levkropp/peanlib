import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sigma-lookup.json')[0],P='Peanlib.ListSigmaKeyNodup.',rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:P+host,sigmaKeySupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true})}
add('NodupKeys.kerase',['α','β','l','d','a','h'],'eraseKeyNodup certificate a l h');
add('notMem_keys_kerase',['α','β','d','a','l','h'],'eraseKeyAbsent certificate a l h');
add('dlookup_kerase',['α','β','d','a','l','h'],'dlookupErase certificate a l h');
add('kinsert_nodupKeys',['α','β','d','a','b','l','h'],'keyInsertNodup certificate a b l h');
add('nodupKeys_dedupKeys',['α','β','d','l'],'dedupKeyNodup certificate l');
add('NodupKeys.kunion',['α','β','l1','l2','d','h1','h2'],'unionKeyNodup certificate l1 l2 h1 h2');
save('.work/fin-functions/plans-sigma-key.json',pretty(rows));
