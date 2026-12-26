import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-count-erase.json')[0],P='Peanlib.ListCountMap.',rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:P+host,countMapSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true})}
add('count_map_of_injective',['α','β','d','law','d2','law2','l','f','hf','a'],'countMap certificate l f hf a');
add('count_eq_count_filter_add',['α','d','P','inst','l','a'],'partCount certificate P l a');
save('.work/fin-functions/plans-count-map.json',pretty(rows));
