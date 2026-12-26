import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sum.json')[0],rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:'Peanlib.ListUnitShape.'+host,unitShapeSupport:true,rawFirst:true,polymorphic:true})}
add('length_iterate',['α','f','a','n'],'iterateLength certificate f a n');
add('length_mapAccumr',['α','β','γ','f','l','s'],'accumLength certificate f l s');
add('length_mapAccumr₂',['α','β','γ','δ','f','l','r','s'],'accum2Length certificate f l r s');
save('.work/fin-functions/plans-unit-shape.json',pretty(rows));
