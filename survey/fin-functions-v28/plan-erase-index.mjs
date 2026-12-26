import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sum.json')[0];
save('.work/fin-functions/plans-erase-index.json',pretty([{...p,name:'List.length_eraseIdx_add_one',binders:['α','l','i','hi'],normalizedType:null,host:'Peanlib.ListEraseIndex.eraseLength certificate l i hi',eraseIndexSupport:true,rawFirst:true,polymorphic:true}]));
