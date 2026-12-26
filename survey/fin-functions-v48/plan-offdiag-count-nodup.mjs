import {json,save,pretty} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-permaux-count.json')[0],q=json('.work/fin-functions/plans-offdiag-index.json')[0],P='Peanlib.ListOffDiagNodup.';
save('.work/fin-functions/plans-offdiag-count.json',pretty([{...p,name:'List.count_offDiag_eq_mul_sub_ite',binders:['α','d','l','a','b'],normalizedType:null,host:'Peanlib.ListOffDiagCount.offDiagCount certificate l a b',subpermCountSupport:true,offDiagCountSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true}]));
const rows=[];
function add(name,binders,host){rows.push({...q,name:'List.'+name,binders,normalizedType:null,host:P+host,offDiagNodupSupport:true,normalizedOnly:false,rawFirst:true,polymorphic:true})}
add('Nodup.offDiag',['α','l','h'],'offDiagNodup certificate l h');
add('Nodup.of_offDiag',['α','l','h'],'ofOffDiagNodup certificate l h');
add('nodup_offDiag',['α','l'],'offDiagNodupIff certificate l');
save('.work/fin-functions/plans-offdiag-nodup.json',pretty(rows));
