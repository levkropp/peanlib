import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const p=loadPlan('.work/fin-functions/plans-listbool.json')[0],rows=[],P='Peanlib.BoolListQuantifiersExact.';
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:P+host,normalizedOnly:false,rawFirst:true,polymorphic:true,boolListQuantifiersSupport:true})}
add('all_iff_forall_prop',['α','p','inst','l'],'allProp certificate p l');
add('any_iff_exists_prop',['α','p','inst','l'],'anyProp certificate p l');
add('any_of_mem',['α','l','a','p','ha','h'],'anyMem certificate p l a ha h');
saveCompactPlan('.work/fin-functions/plans-bool-list-quantifiers-exact.json',rows);