import {vars,v,s,add,mul,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,induct,request} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {modEq} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,weaken,change} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,n,m,k,i,x,y,z,u,vv]=vars('input stride sum stride2 n modulus k i x y z u v')
for(const [name,op,start] of [['sum',add,0],['prod',mul,1]]){
 const steps=every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),op(y,x))))
 const inputs=every([i,x],impl(lt(i,n),entry(a,b,i,x),modEq(m,x,start)))
 const goal=k=>{const y=v('value');return all(y,impl(le(k,n),entry(c,d,k,y),modEq(m,y,start)))}
 const step=(k,x,y)=>{const [i,u,v]=vars('index input sum');return invoke([i,u,v],[lt(i,n),entry(a,b,i,u),entry(c,d,i,v)],entry(c,d,s(i),op(v,u)),[k,x,y])}
 const input=(k,x)=>{const [i,u]=vars('index value');return invoke([i,u],[lt(i,n),entry(a,b,i,u)],modEq(m,u,start),[k,x])}
 const ih=(k,vv)=>{const y=v('sum');return invoke([y],[le(k,n),entry(c,d,k,y)],modEq(m,y,start),[vv],[weaken(k,n),'hyp'])}
 const base=gen(y,intros(2,change(t=>modEq(m,t,start),start,y,sym(sameEntry(c,d,0,y,start)),use('nat_mod_eq_refl',m,start))))
 const next=gen(y,intros(2,obtain(x,entry(a,b,k,x),readEntry(a,b,k),obtain(u,entry(c,d,k,u),readEntry(c,d,k),
   change(t=>modEq(m,t,start),op(u,x),y,sym(sameEntry(c,d,s(k),y,op(u,x),'hyp',step(k,x,u))),
   change(t=>modEq(m,op(u,x),t),op(start,start),start,'ring',
     mp(modEq(m,x,start),mp(modEq(m,u,start),use('nat_mod_eq_'+(name==='sum'?'add':'mul'),m,u,start,x,start),ih(k,u)),input(k,x))))))))
 lemma('nat_list_'+name+'_constant_mod',[a,b,c,d,n,m],[steps,entry(c,d,0,start),inputs],all(k,goal(k)),induct(k,base,next))
}
const lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1]
const req=['nat_list_sum_constant_mod','nat_list_prod_constant_mod'].map(request),custom=[...new Map(req.flatMap(r=>r[2][0]==='library'?r[2][1]:[]).map(e=>[e[0],e])).values()].filter(e=>!known.has(e[0]))
const [s1,s2]=req.map(r=>r[2][0]==='library'?r[2][2]:r[2]),task=['pa',['and',app,['and',req[0][1],req[1][1]]],'?'],proof=['library',custom,['both',['use','beta_append'],['both',s1,s2]]]
const rows=[],ns='Peanlib.NatModList.'
function addRow(name,normalizedType,host){rows.push({name:'Nat.ModEq.'+name,task,proof,ast:task[1],id:'natmodlist_'+sha(line(task)).slice(0,16),binders:['n','l','h'],normalizedType,host:ns+host,findSupport:true,listModSupport:true,rawBoth:true})}
addRow('listSum_zero','∀ {n:Nat} {l:List Nat}, (∀ x∈l, Nat.ModEq n x 0)→Nat.ModEq n ('+ns+'sumNat l) 0','sumMod certificate n l h')
addRow('listProd_one','∀ {n:Nat} {l:List Nat}, (∀ x∈l, Nat.ModEq n x 1)→Nat.ModEq n ('+ns+'prodNat l) 1','prodMod certificate n l h')
save('.work/fin-functions/plans-listmod.json',JSON.stringify(rows));console.log('planned',rows.length)
