import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const lib=json('pa.json'),names=['choose_first','choose_empty','choose_pascal','choose_unique'];
const forms=names.map(n=>lib.find(e=>e[0]===n)[1]);
const body=forms.reduceRight((r,l)=>['and',l,r]),proof=names.map(n=>['use',n]).reduceRight((r,l)=>['both',l,r]),task=['pa',body,'?'];
const rows=[{name:'List.length_sublistsLen',task,proof,ast:task[1],id:'listchoose_'+sha(line(task)).slice(0,16),binders:['α','k','l'],normalizedType:null,host:'Peanlib.ListChooseShape.sublistsLenLength certificate l k',chooseShapeSupport:true,rawFirst:true,polymorphic:true}];
save('.work/fin-functions/plans-choose-shape.json',pretty(rows));
