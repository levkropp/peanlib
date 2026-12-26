import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const p=json('.work/fin-functions/plans-sum.json')[0],lib=json('pa.json'),fact=lib.find(e=>e[0]==='factorial_at_succ')[1],ast=['and',p.ast,fact],task=['pa',ast,'?'],proof=['library',p.proof[1],['both',p.proof[2],['use','factorial_at_succ']]],rows=[];
const prefix='Peanlib.ListPermRecClean.';
function add(name,binders,normalizedType,host){rows.push({...p,name:'List.'+name,task,ast,proof,id:'listpermfac_'+sha(line(task)).slice(0,16),binders,normalizedType,host:'Peanlib.ListPermutationFactorial.'+host,unitShapeSupport:true,eraseIndexSupport:true,productShapeSupport:true,permLengthSupport:true,permFactorialSupport:true,rawBoth:true,polymorphic:true})}
add('length_permutationsAux',['α','ts','is'],'∀ {α:Type u} (ts is:List α), ('+prefix+'permAuxCF ts is).length+Nat.factorial is.length=Nat.factorial (ts.length+is.length)','auxFactorial certificate ts is');
add('length_permutations',['α','l'],'∀ {α:Type u} (l:List α), ('+prefix+'permCF l).length=Nat.factorial l.length','permFactorial certificate l');
save('.work/fin-functions/plans-perm-factorial.json',pretty(rows));
