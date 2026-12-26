import {vars,v,s,add,mul,lt,le,eq,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,have,both,mp,sym,via,rw,induct,request} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {modEq} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,weaken,change} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,e,f,g,h,n,m,k,i,x,y,u,vv,w,z]=vars('input1 stride1 sum1 stride2 input2 stride3 sum2 stride4 n modulus k i inputL inputR accumulatorL accumulatorR sum1 sum2')
for(const [name,op,start] of [['sum',add,0],['prod',mul,1]]){
 const steps=(a,b,c,d,n)=>{const [i,x,y]=vars('i x y');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),op(y,x))))}
 const inputs=every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(e,f,i,y),modEq(m,x,y)))
 const goal=k=>{const [x,y]=vars('lhs rhs');return every([x,y],impl(le(k,n),entry(c,d,k,x),entry(g,h,k,y),modEq(m,x,y)))}
 const step=(a,b,c,d,k,x,y)=>{const [i,u,v]=vars('index input sum');return invoke([i,u,v],[lt(i,n),entry(a,b,i,u),entry(c,d,i,v)],entry(c,d,s(i),op(v,u)),[k,x,y])}
 const input=(k,x,y)=>{const [i,u,v]=vars('index valueL valueR');return invoke([i,u,v],[lt(i,n),entry(a,b,i,u),entry(e,f,i,v)],modEq(m,u,v),[k,x,y])}
 const ih=(k,u,vv)=>{const [x,y]=vars('lhs rhs');return invoke([x,y],[le(k,n),entry(c,d,k,x),entry(g,h,k,y)],modEq(m,x,y),[u,vv],[weaken(k,n),'hyp','hyp'])}
 const base=gens([w,z],intros(3,change(t=>modEq(m,t,z),start,w,sym(sameEntry(c,d,0,w,start)),change(t=>modEq(m,start,t),start,z,sym(sameEntry(g,h,0,z,start)),use('nat_mod_eq_refl',m,start)))))
 const combine=mp(modEq(m,x,y),mp(modEq(m,u,vv),use('nat_mod_eq_'+(name==='sum'?'add':'mul'),m,u,vv,x,y),ih(k,u,vv)),input(k,x,y))
 const next=gens([w,z],intros(3,obtain(x,entry(a,b,k,x),readEntry(a,b,k),
 obtain(y,entry(e,f,k,y),readEntry(e,f,k),obtain(u,entry(c,d,k,u),readEntry(c,d,k),obtain(vv,entry(g,h,k,vv),readEntry(g,h,k),
   change(t=>modEq(m,t,z),op(u,x),w,sym(sameEntry(c,d,s(k),w,op(u,x),'hyp',step(a,b,c,d,k,x,u))),
   change(t=>modEq(m,op(u,x),t),op(vv,y),z,sym(sameEntry(g,h,s(k),z,op(vv,y),'hyp',step(e,f,g,h,k,y,vv))),combine))))))))
 lemma('nat_list_pair_'+name+'_modeq',[a,b,c,d,e,f,g,h,n,m],[steps(a,b,c,d,n),steps(e,f,g,h,n),entry(c,d,0,start),entry(g,h,0,start),inputs],all(k,goal(k)),induct(k,base,next))
}
const lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1]
const req=['nat_list_pair_sum_modeq','nat_list_pair_prod_modeq'].map(request),custom=[...new Map(req.flatMap(r=>r[2][0]==='library'?r[2][1]:[]).map(e=>[e[0],e])).values()].filter(e=>!known.has(e[0]))
const [s1,s2]=req.map(r=>r[2][0]==='library'?r[2][2]:r[2]),task=['pa',['and',app,['and',req[0][1],req[1][1]]],'?'],proof=['library',custom,['both',['use','beta_append'],['both',s1,s2]]]
const rows=[],ns='Peanlib.NatModMapPair.'
function addRow(name,normalizedType,host){rows.push({name:'Nat.ModEq.'+name,task,proof,ast:task[1],id:'natmodpair_'+sha(line(task)).slice(0,16),binders:['α','n','l','f','g','h'],normalizedType,host:ns+host,findSupport:true,listModSupport:true,mapListSupport:true,mapPairSupport:true,rawBoth:true,polymorphic:true})}
addRow('listSum_map','∀ {α:Type u} {n:Nat} {l:List α} {f g:α→Nat}, (∀ x∈l,Nat.ModEq n (f x) (g x))→Nat.ModEq n (Peanlib.NatModList.sumNat (l.map f)) (Peanlib.NatModList.sumNat (l.map g))','sumMap certificate n l f g h')
addRow('listProd_map','∀ {α:Type u} {n:Nat} {l:List α} {f g:α→Nat}, (∀ x∈l,Nat.ModEq n (f x) (g x))→Nat.ModEq n (Peanlib.NatModList.prodNat (l.map f)) (Peanlib.NatModList.prodNat (l.map g))','prodMap certificate n l f g h')
save('.work/fin-functions/plans-mappair.json',JSON.stringify(rows));console.log('planned',rows.length)
