import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-destutter-exact.json')[0],P='Peanlib.DestutterMapExact.',rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,host:P+host,normalizedType:null,destutterMapExactSupport:true})}
add('map_destutter',['α','β','R','inst','S','instS','f','l','h'],'mapAll certificate R S f l h');
add('map_destutter_ne',['α','β','l','f','hf','inst','instB'],'mapNe certificate f l hf');
add('Pairwise.destutter_eq_dedup',['α','inst','R','ha','l','h'],'pairwiseDedup certificate R l h');
save('.work/fin-functions/plans-destutter-map-exact.json',pretty(rows));
