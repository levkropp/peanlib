import {loadPlan,saveCompactPlan} from './plan-compact.mjs';
const p=loadPlan('.work/fin-functions/plans-list-lattice-exact.json')[0], E='Peanlib.ListLatticeExtraExact.', B='Peanlib.ListBagClean.bagCF',D='Peanlib.ListDedupCount.decMemCF', rows=[];
function add(n,binders,h,t=null){rows.push({...p,name:'List.'+n,binders,host:E+h,normalizedType:t,normalizedOnly:false,rawFirst:true,polymorphic:true,listLatticeExtraSupport:true})}
add('inter_reverse',['α','inst','l','r'],'interRev certificate l r');
add('inter_nil',['α','inst','l'],'interNilLeft certificate l');
const simple='∀ {α:Type u} [DecidableEq α] (l:List α), ';
add('nil_bagInter',['α','inst','l'],'bagNilLeft certificate l',simple+B+' [] l=[]');
add('bagInter_nil',['α','inst','l'],'bagNilRight certificate l',simple+B+' l []=[]');
add('bagInter_cons_of_not_mem',['α','l','a','inst','r','h'],'bagConsRightAbsent certificate a l r h','∀ {α:Type u} {l:List α} {a:α} [DecidableEq α] (r:List α), a∉l → '+B+' l (a::r)='+B+' l r');
const base='∀ {α:Type u} {l r:List α} {a:α} [DecidableEq α], ';
add('bagInter_erase_of_not_mem',['α','l','r','a','inst','h'],'bagEraseRightAbsent certificate a l r h',base+'a∉l → '+B+' l (r.erase a)='+B+' l r');
add('erase_bagInter_of_not_mem',['α','l','r','a','inst','h'],'bagEraseLeftAbsent certificate a l r h',base+'a∉r → '+B+' (l.erase a) r='+B+' l r');
const sing='∀ {α:Type u} {l:List α} [DecidableEq α] (a:α), ',rhs='=@ite (List α) (a∈l) ('+D+' a l) [a] []';
add('singleton_bagInter',['α','l','inst','a'],'singletonBag certificate a l',sing+B+' [a] l'+rhs);
add('bagInter_singleton',['α','l','inst','a'],'bagSingleton certificate a l',sing+B+' l [a]'+rhs);
add('Sublist.bagInter_inter',['α','l','r','inst'],'bagSublistInter certificate l r','∀ {α:Type u} {l r:List α} [DecidableEq α], ('+B+' l r).Sublist (l.inter r)');
const c=saveCompactPlan('.work/fin-functions/plans-list-lattice-extra-exact.json',rows);
console.log('compact plan rows',rows.length,'expanded SHA',c.expandedSHA256);
