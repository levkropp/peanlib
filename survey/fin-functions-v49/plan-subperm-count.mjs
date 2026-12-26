import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-count-erase.json')[0],P='Peanlib.ListSubpermCount.',rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:P+host,subpermCountSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true})}
add('subperm_iff_count',['α','l1','l2','d'],'subpermIff certificate l1 l2');
add('perm_replicate_append_replicate',['α','d','l','a','b','m','n','h'],'permReplicatePair certificate l a b m n h');
save('.work/fin-functions/plans-subperm-count.json',pretty(rows));
