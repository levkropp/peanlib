import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-find.json')[0],rows=[],ns='Peanlib.FinOptionPredicate.',cl='Peanlib.FinOptionFind.find',f='Peanlib.FinFindClean.find',bo='∀ {n:Nat} {p:Fin n→Bool}',pr='∀ {n:Nat} {p:Fin n→Prop} [DecidablePred p]',a='(fun i=>p i=true)'
function add(name,binders,normalizedType,host){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:ns+host,optionSupport:true})}
add('find?_eq_some_find_of_exists',['n','p','h'],bo+' (h:∃i,p i=true), '+cl+' p=some ('+f+' '+a+' h)','eqSomeOfExists certificate p h')
add('mem_find?_iff',['n','p','i'],bo+' {i:Fin n}, i ∈ '+cl+' p ↔ p i=true ∧ ∀ j:Fin n, j<i→¬p j=true','memIff certificate p i')
add('find?_eq_some_find_of_isSome',['n','p','h'],bo+' (h:('+cl+' p).isSome), '+cl+' p=some ('+f+' '+a+' ('+ns+'existsOfIsSome p h))','someOfIsSome certificate p h')
add('get_find?_eq_find_of_eq_true',['n','i','p','h'],'∀ {n:Nat} {i:Fin n} {p:Fin n→Bool} (h:p i=true), ('+cl+' p).get ('+ns+'isSomeOfEqTrue p i h)='+f+' '+a+' ⟨i,h⟩','getOfEqTrue certificate p i h')
add('find?_decide_get_eq_find',['n','p','inst','h'],pr+' (h:∃i,p i), ('+cl+' (fun i=>decide (p i))).get ('+ns+'isSomeDecide p h)='+f+' p h','getDecide certificate p h')
add('find_mem_find?_decide',['n','p','inst','h'],pr+' (h:∃i,p i), '+f+' p h ∈ '+cl+' (fun i=>decide (p i))','memDecide certificate p h')
save('.work/fin-functions/plans-option.json',JSON.stringify(rows));console.log('planned',rows.length)
