import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-listmod.json')[0],rows=[]
for(const [name,value,op,host] of [['listSum_map_zero','0','sumNat','sumMapZero'],['listProd_map_one','1','prodNat','prodMapOne']]){
 rows.push({...p,name:'Nat.ModEq.'+name,binders:['α','n','l','f','h'],normalizedType:'∀ {α:Type u} {n:Nat} {l:List α} {f:α→Nat}, (∀ x∈l,Nat.ModEq n (f x) '+value+')→Nat.ModEq n (Peanlib.NatModList.'+op+' (l.map f)) '+value,host:'Peanlib.NatModMapList.'+host+' certificate n l f h',mapListSupport:true,polymorphic:true})
}
save('.work/fin-functions/plans-maplist.json',JSON.stringify(rows));console.log('planned',rows.length)
