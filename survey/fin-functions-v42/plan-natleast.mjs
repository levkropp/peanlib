import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-find.json')[0],rows=[{...p,name:'Nat.isLeast_find',binders:['p','inst','h'],normalizedType:'∀ {p:Nat→Prop} [DecidablePred p] (h:∃n,p n), p (Peanlib.NatFindClean.find p h) ∧ ∀ i,p i→Peanlib.NatFindClean.find p h≤i',host:'Peanlib.NatLeastFind.least certificate p h',natFindSupport:true,leastSupport:true,rawBoth:true}]
save('.work/fin-functions/plans-natleast.json',JSON.stringify(rows))
