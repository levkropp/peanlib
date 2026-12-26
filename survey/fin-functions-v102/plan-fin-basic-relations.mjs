import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const p=loadPlan('.work/fin-functions/plans-fin-basic-exact.json')[0],rows=[],P='Peanlib.FinBasicRelations.';
function add(name,binders,host,polymorphic=false){rows.push({...p,name:'Fin.'+name,binders,normalizedType:null,host:P+host,normalizedOnly:false,rawFirst:true,polymorphic,finBasicRelationsSupport:true})}
add('strong_induction_on',['n','P','h','i'],'strongInd certificate h i');
add('liftFun_iff_succ',['n','α','r','inst','f'],'liftSucc certificate r f',true);
saveCompactPlan('.work/fin-functions/plans-fin-basic-relations.json',rows);