import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sum.json')[0];
save('.work/fin-functions/plans-select-shape.json',pretty([{...p,name:'List.length_of_sublistsLen',binders:['α','k','l','s','h'],normalizedType:null,host:'Peanlib.ListSelectLength.selectLength certificate l s k h',unitShapeSupport:true,selectShapeSupport:true,rawFirst:true,polymorphic:true}]));
