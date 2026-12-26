import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-find.json')[0],rows=[],ns='Peanlib.FinNatFind.',F='Peanlib.FinFindClean.find',N='Peanlib.NatFindClean.find'
function add(name,binders,normalizedType,host){rows.push({...p,name:'Fin.'+name,binders,normalizedType,host:ns+host,natFindSupport:true,finNatSupport:true})}
add('val_find',['n','p','inst','h'],'∀ {n:Nat} {p:Fin n→Prop} [DecidablePred p] (h:∃ i,p i), ('+F+' p h).val='+N+' ('+ns+'bounded p) ('+ns+'boundedExists p h)','valFind certificate p h')
add('find_nat_lt',['n','p','inst','h'],'∀ {n:Nat} {p:Nat→Prop} [DecidablePred p] (h:∃k,k<n ∧ p k), '+N+' p ('+ns+'natExists p h)=('+F+' (fun i:Fin n=>p i.val) ('+ns+'finExists p h)).val','natLt certificate p h')
save('.work/fin-functions/plans-finnat.json',JSON.stringify(rows));console.log('planned',rows.length)
