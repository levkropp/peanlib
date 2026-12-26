import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-count-erase.json')[0],q=json('.work/fin-functions/plans-offdiag-index.json')[0],P='Peanlib.ListSigmaLookup.',rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:P+host,sigmaLookupSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true})}
add('lookupAll_eq_nil',['α','β','d','a','l'],'lookupNil certificate a l');
add('lookupAll_length_le_one',['α','β','d','a','l','h'],'lookupBound certificate a l h');
add('lookupAll_eq_dlookup',['α','β','d','a','l','h'],'lookupEqD certificate a l h');
add('lookupAll_nodup',['α','β','d','a','l','h'],'lookupNodup certificate a l h');
add('perm_lookupAll',['α','β','d','a','l1','l2','h','hp'],'lookupPerm certificate a l1 l2 h hp');
save('.work/fin-functions/plans-sigma-lookup.json',pretty(rows));
save('.work/fin-functions/plans-zip-snd.json',pretty([{...q,name:'List.nodup_zipIdx_map_snd',binders:['α','l'],normalizedType:null,host:'Peanlib.ListZipSnd.zipSndNodup certificate l 0',zipSndSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true}]));
