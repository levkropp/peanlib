import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const p=loadPlan('.work/fin-functions/plans-listbool.json')[0],rows=[],P='Peanlib.MultisetSmallCountExact.',C='Peanlib.MultisetCountClean.countCF',F=P+'fromList',A='∀ {α:Type u} ',E=A+'[DecidableEq α] ';
function add(name,binders,host,normalizedType){rows.push({...p,name:'Multiset.'+name,binders,normalizedType,host:P+host,normalizedOnly:false,rawFirst:true,polymorphic:true,multisetCountSupport:true,multisetSmallCountSupport:true})}
add('coe_countP',['α','p','inst','l'],'coeCountP certificate p l',A+'(p:α→Prop) [DecidablePred p] (l:List α), '+C+' p ('+F+' l)=l.countP (fun a=>decide (p a))');
add('countP_zero',['α','p','inst'],'countPZero certificate p',A+'(p:α→Prop) [DecidablePred p], '+C+' p ('+F+' [])=0');
add('coe_count',['α','inst','a','l'],'coeCount certificate a l',E+'(a:α) (l:List α), '+C+' (a=·) ('+F+' l)='+P+'listCountCF a l');
add('count_zero',['α','inst','a'],'countZeroQ certificate a',E+'(a:α), '+C+' (a=·) ('+F+' [])=0');
add('count_singleton_self',['α','inst','a'],'countSingleSelf certificate a',E+'(a:α), '+C+' (a=·) ('+F+' [a])=1');
add('count_singleton',['α','inst','a','b'],'countSingle certificate a b',E+'(a b:α), '+C+' (a=·) ('+F+' [b])=(if a=b then 1 else 0)');
saveCompactPlan('.work/fin-functions/plans-multiset-small-count-exact.json',rows);