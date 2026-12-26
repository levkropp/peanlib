import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-count-map.json')[0];
save('.work/fin-functions/plans-permaux-count.json',pretty([{...p,name:"List.count_permutations'Aux_self",binders:['α','d','l','x'],normalizedType:null,host:'Peanlib.ListPermAuxCount.auxCount certificate l x',permAuxCountSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true}]));
