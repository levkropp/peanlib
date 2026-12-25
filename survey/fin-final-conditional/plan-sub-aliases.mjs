import {json,save} from '../../tools/environment.mjs'
const L=json('.work/fin-gcd6/plans-subcast.json').find(r=>r.name==='Fin.val_sub_castLT_of_le')
const H='Fin.eq_of_val_eq certificate',ha='(Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun e => ha (Fin.eq_of_val_eq e)))'
const rename=(r,s,t)=>r.replace(/\bm\b/g,s).replace(/\bn\b/g,t)
function adapt(name,b,from,to,aBound,host,normalizedType){
 const args=L.args.map((s,i)=>i===0?from:i===1?to:i===10?aBound:rename(s,'OLDMOD','NEWMOD').replaceAll('OLDMOD',from).replaceAll('NEWMOD',to).replace(/\bha\b/g,aBound))
 return {...L,name:'Fin.'+name,binders:b,args,host,normalizedType}
}
const predArgs=L.args.map((s,i)=>i===0?'(n+1)':i===1?'n':s.replace(/\bm\b/g,'(n+1)').replace(/\bha\b/g,ha))
const succArgs=L.args.map((s,i)=>i===0?'n':i===1?'(n+1)':rename(s,'OLDMOD','NEWMOD').replaceAll('OLDMOD','n').replaceAll('NEWMOD','(n+1)').replace(/\bha\b/g,'(Nat.lt_succ_of_lt a.isLt)'))
const addArgs=L.args.map((s,i)=>i===0?'n':i===1?'(n+m)':rename(s,'OLDMOD','NEWMOD').replaceAll('OLDMOD','n').replaceAll('NEWMOD','(n+m)').replace(/\bha\b/g,'(Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right n m))'))
const F=(n,bound)=>'(⟨('+n+'-b.val+a.val)%'+n+',Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) '+bound+')⟩ : Fin '+n+')',FR=(m,n,bound)=>'(⟨('+m+'-b.val+a.val)%'+m+',Peanlib.FinSubCastBound.bound a.isLt b.isLt '+bound+' h⟩ : Fin '+n+')'
const rows=[
 {...L,name:'Fin.sub_castLT_eq_castLT_sub_of_le',host:H,subCastBound:true,normalizedType:'∀ {n m : Nat} {a b : Fin m} (ha : a.val<n) (h : b.val≤a.val), '+F('n','ha')+' = '+FR('m','n','ha')},
 {...L,name:'Fin.val_sub_castPred_of_le',binders:['n','a','b','ha','h'],args:predArgs,host:'certificate',normalizedType:'∀ {n : Nat} {a b : Fin (n+1)}, a ≠ Fin.last n → b.val≤a.val → (n-b.val+a.val)%n = ((n+1)-b.val+a.val)%(n+1)'},
 {...L,name:'Fin.sub_castPred_eq_castPred_sub_of_le',binders:['n','a','b','ha','h'],args:predArgs,host:H,subCastBound:true,normalizedType:'∀ {n : Nat} {a b : Fin (n+1)} (ha : a ≠ Fin.last n) (h : b.val≤a.val), '+F('n',ha)+' = '+FR('(n+1)','n',ha)},
 {...L,name:'Fin.sub_castSucc_eq_castSucc_sub_of_le',binders:['n','a','b','h'],args:succArgs,host:H,normalizedType:null},
 {...L,name:'Fin.sub_castAdd_eq_castAdd_sub_of_le',binders:['m','n','a','b','h'],args:addArgs,host:H,normalizedType:null}
]
save('.work/fin-gcd6/plans-sub-aliases.json',JSON.stringify(rows))

