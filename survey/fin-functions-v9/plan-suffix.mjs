import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-find.json')[0],rows=[],ns='Peanlib.FinSuffixFind.',f='Peanlib.FinFindClean.find',q='(fun i=>p i.succ)',z=ns+'zero n',pr='∀ {n:Nat} {p:Fin (n+1)→Prop} [DecidablePred p] (h:∃i,p i), '
function add(name,binders,normalizedType,host){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:ns+host,suffixSupport:true})}
add('find_of_not_zero',['n','p','inst','h','h0'],pr+'∀ (h0:¬p ('+z+')), '+f+' p h=('+f+' '+q+' ('+ns+'tailExists p h h0)).succ','notZero certificate p h h0')
add('find_eq_dite',['n','p','inst','h'],pr+f+' p h=if h0:p ('+z+') then '+z+' else ('+f+' '+q+' ('+ns+'tailExists p h h0)).succ','eqDite certificate p h')
add('find_of_find_le',['m','n','p','inst','h','hm'],'∀ {m n:Nat} {p:Fin (m+n)→Prop} [DecidablePred p] {h:∃i,p i} (hm:m≤('+f+' p h).val), '+f+' p h=('+f+' (fun i=>p (i.natAdd m)) ('+ns+'offsetExists p h (Peanlib.FinFindClean.findSpec p h) hm)).natAdd m','offset certificate p h hm')
save('.work/fin-functions/plans-suffix.json',JSON.stringify(rows));console.log('planned',rows.length)
