import './plan-natcountextra.mjs'
import {vars,v,s,add,lt,le,eq,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,have,both,mp,sym,via,rw,induct,request} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,weaken} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,e,f,g,h,n,k,i,x,y,z,u,vv]=vars('input stride sum sumstride input2 stride2 sum2 sumstride2 n k i x y z u v')
const steps=(a,b,c,d,n)=>{const [i,x,y]=vars('i x y');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),add(y,x))))}
const inputs=every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(e,f,i,y),eq(add(x,y),1)))
const goal=k=>{const [y,z]=vars('lhs rhs');return every([y,z],impl(le(k,n),entry(c,d,k,y),entry(g,h,k,z),eq(add(y,z),k)))}
const input=(k,x,y)=>{const [i,u,v]=vars('index lhs rhs');return invoke([i,u,v],[lt(i,n),entry(a,b,i,u),entry(e,f,i,v)],eq(add(u,v),1),[k,x,y])}
const ih=(k,u,vv)=>{const [y,z]=vars('sumL sumR');return invoke([y,z],[le(k,n),entry(c,d,k,y),entry(g,h,k,z)],eq(add(y,z),k),[u,vv],[weaken(k,n),'hyp','hyp'])}
const base=gens([y,z],intros(3,have(eq(y,0),sameEntry(c,d,0,y,0),have(eq(z,0),sameEntry(g,h,0,z,0),rw(y,0,'hyp',rw(z,0,'hyp'))))))
const endEq=via(add(add(u,x),add(vv,i)),rw(y,add(u,x),'hyp',rw(z,add(vv,i),'hyp')),add(add(u,vv),add(x,i)),'ring',add(k,add(x,i)),rw(add(u,vv),k,'hyp'),rw(add(x,i),1,'hyp'))
const next=gens([y,z],intros(3,obtain(x,entry(a,b,k,x),readEntry(a,b,k),
 obtain(i,entry(e,f,k,i),readEntry(e,f,k),obtain(u,entry(c,d,k,u),readEntry(c,d,k),obtain(vv,entry(g,h,k,vv),readEntry(g,h,k),
 have(eq(add(u,vv),k),ih(k,u,vv),have(eq(add(x,i),1),input(k,x,i),
   have(eq(y,add(u,x)),apply('nat_count_coded_step',[a,b,c,d,n,k,x,u,y]),
   have(eq(z,add(vv,i)),apply('nat_count_coded_step',[e,f,g,h,n,k,i,vv,z]),endEq))))))))))
lemma('list_bool_count_partition',[a,b,c,d,e,f,g,h,n],[steps(a,b,c,d,n),steps(e,f,g,h,n),entry(c,d,0,0),entry(g,h,0,0),inputs],all(k,goal(k)),induct(k,base,next))
const lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1]
const names=['nat_count_coded_bound','nat_count_coded_extremes','list_bool_count_partition'],req=names.map(request)
const custom=[...new Map(req.flatMap(r=>r[2][0]==='library'?r[2][1]:[]).map(e=>[e[0],e])).values()].filter(e=>!known.has(e[0]))
const scripts=req.map(r=>r[2][0]==='library'?r[2][2]:r[2]),formula=req.map(r=>r[1])
const task=['pa',['and',app,formula.reduceRight((r,l)=>['and',l,r])],'?'],proof=['library',custom,['both',['use','beta_append'],scripts.reduceRight((r,l)=>['both',l,r])]]
const rows=[],ns='Peanlib.ListBoolCount.'
function addRow(name,binders,host){rows.push({name:'List.'+name,task,proof,ast:task[1],id:'listboolcount_'+sha(line(task)).slice(0,16),binders,normalizedType:null,host:ns+host,findSupport:true,countSupport:true,natCountSupport:true,natCountExtra:true,listBoolSupport:true,rawFirst:true,polymorphic:true})}
addRow('length_eq_length_filter_add',['α','l','p'],'partition certificate l p')
addRow('countP_lt_length_iff',['α','l','p'],'ltLength certificate l p')
addRow('count_lt_length_iff',['α','inst','inst2','l','a'],'countLtLength certificate l a')
save('.work/fin-functions/plans-listbool.json',JSON.stringify(rows));console.log('planned',rows.length)
