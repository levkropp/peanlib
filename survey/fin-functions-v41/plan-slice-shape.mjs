import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-natcountextra.json')[0],rows=[];
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:'Peanlib.ListSliceShape.'+host,sliceShapeSupport:true,rawFirst:true,polymorphic:true})}
add('length_dropSlice',['α','i','j','l'],'sliceLength certificate i j l');
add('length_dropSlice_lt',['α','i','j','hj','l','hi'],'sliceLt certificate i j hj l hi');
save('.work/fin-functions/plans-slice-shape.json',pretty(rows));
