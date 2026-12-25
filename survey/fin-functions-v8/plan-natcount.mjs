import {vars,v,s,add,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,induct,request,cases,absurd} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,strict,ltLe,unsucc,weaken,change,eqLE,plus,succLe,ne} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,n,k,i,j,x,y,z,u]=vars('input stride sum stride2 n k i j x y z u')
const steps=(a,b,c,d,n)=>{const [i,x,y]=vars('stepIndex stepInput stepAccum');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),add(y,x))))}
const step=(i,x,y,h0,h1,h2)=>{const [j,u,v]=vars('stepIndex stepInput stepAccum');return invoke([j,u,v],[lt(j,n),entry(a,b,j,u),entry(c,d,j,v)],entry(c,d,s(j),add(v,u)),[i,x,y],[h0,h1,h2])}
const bits=every([i,x],impl(lt(i,n),entry(a,b,i,x),le(x,1)))
const bit=(i,x)=>{const [j,u]=vars('index value');return invoke([j,u],[lt(j,n),entry(a,b,j,u)],le(u,1),[i,x])}
lemma('nat_count_coded_zero',[c,d,y],[entry(c,d,0,0),entry(c,d,0,y)],eq(y,0),sameEntry(c,d,0,y,0))
lemma('nat_count_coded_step',[a,b,c,d,n,k,x,y,z],[steps(a,b,c,d,n),lt(k,n),entry(a,b,k,x),entry(c,d,k,y),entry(c,d,s(k),z)],eq(z,add(y,x)),
  sameEntry(c,d,s(k),z,add(y,x),'hyp',step(k,x,y,'hyp','hyp','hyp')))
const bgoal=k=>{const y=v('sum');return all(y,impl(le(k,n),entry(c,d,k,y),le(y,k)))}
const bih=(k,y,h)=>{const x=v('sum');return invoke([x],[le(k,n),entry(c,d,k,x)],le(x,k),[y],[h,'hyp'])}
const bbase=gen(y,intros(2,fromEq(y,0,sameEntry(c,d,0,y,0))))
const bnext=gen(y,intros(2,obtain(x,entry(a,b,k,x),readEntry(a,b,k),obtain(u,entry(c,d,k,u),readEntry(c,d,k),
  have(eq(y,add(u,x)),apply('nat_count_coded_step',[a,b,c,d,n,k,x,u,y]),
  change(t=>le(t,s(k)),add(u,x),y,sym(),change(t=>le(add(u,x),t),add(k,1),s(k),'ring',plus(u,k,x,1,bih(k,u,weaken(k,n)),bit(k,x)))))))))
lemma('nat_count_coded_bound',[a,b,c,d,n],[steps(a,b,c,d,n),entry(c,d,0,0),bits],all(k,bgoal(k)),induct(k,bbase,bnext))
const monoTail=(k,y)=>{const [i,x]=vars('index value');return every([i,x],impl(le(i,k),entry(c,d,i,x),le(x,y)))}
const mgoal=k=>{const y=v('sum');return all(y,impl(le(k,n),entry(c,d,k,y),monoTail(k,y)))}
const mih=(k,u,i,x,h0,h1)=>{const [y,j,z]=vars('sum index value');const d0=invoke([y],[le(k,n),entry(c,d,k,y)],monoTail(k,y),[u],[h0,'hyp']);return invoke([j,z],[le(j,k),entry(c,d,j,z)],le(z,u),[i,x],[h1,'hyp'],d0)}
const mbase=gen(y,intros(2,gens([i,x],intros(2,
  have(eq(i,0),eqLE(i,0,'hyp',zero(i)),fromEq(x,y,sameEntry(c,d,0,x,y,change(t=>entry(c,d,t,x),i,0,'hyp','hyp'),'hyp')))))))
const mnext=gen(y,intros(2,obtain(u,entry(c,d,k,u),readEntry(c,d,k),obtain(z,entry(a,b,k,z),readEntry(a,b,k),
  have(eq(y,add(u,z)),apply('nat_count_coded_step',[a,b,c,d,n,k,z,u,y]),
    gens([i,x],intros(2,cases(le(x,y),eq(i,s(k)),
      fromEq(x,y,sameEntry(c,d,s(k),x,y,change(t=>entry(c,d,t,x),i,s(k),'hyp','hyp'),'hyp')),
      trans(x,u,y,mih(k,u,i,x,weaken(k,n,'hyp'),unsucc(i,k,strict(i,s(k),'hyp','hyp'))),
        change(t=>le(u,t),add(u,z),y,sym(),change(t=>le(t,add(u,z)),add(u,0),u,'ring',plus(u,u,0,z,refl(u),zero(z)))))))))))))
lemma('nat_count_coded_mono',[a,b,c,d,n],[steps(a,b,c,d,n)],all(k,mgoal(k)),induct(k,mbase,mnext))
const lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1]
const names=['nat_count_coded_zero','nat_count_coded_step','nat_count_coded_bound','nat_count_coded_mono']
const req=names.map(request)
const custom=[...new Map(req.flatMap(r=>r[2][0]==='library'?r[2][1]:[]).map(e=>[e[0],e])).values()].filter(e=>!known.has(e[0]))
const scripts=req.map(r=>r[2][0]==='library'?r[2][2]:r[2]),formula=req.map(r=>r[1])
const task=['pa',['and',app,formula.reduceRight((r,l)=>['and',l,r])],'?'],proof=['library',custom,['both',['use','beta_append'],scripts.reduceRight((r,l)=>['both',l,r])]]
const rows=[],ns='Peanlib.NatCountPA.'
function addRow(name,binders,host){rows.push({name:'Nat.'+name,task,proof,ast:task[1],id:'natcount_'+sha(line(task)).slice(0,16),binders,normalizedType:null,host:ns+host,findSupport:true,countSupport:true,natCountSupport:true,rawFirst:true})}
addRow('count_zero',['p','inst'],'zero certificate p')
addRow('count_le',['p','inst','n'],'le certificate p n')
addRow('count_succ',['p','inst','n'],'succ certificate p n')
addRow('count_monotone',['p','inst','a','b','h'],'mono certificate p a b h');rows.at(-1).rawFirst=false;rows.at(-1).rawBoth=true;rows.at(-1).normalizedType='∀ (p:Nat→Prop) [DecidablePred p] {a b:Nat}, a≤b→Nat.count p a≤Nat.count p b'
addRow('count_one',['p','inst'],'one certificate p')
addRow('count_succ_eq_succ_count',['p','inst','n','h'],'succEq certificate p n h')
addRow('count_succ_eq_count',['p','inst','n','h'],'succZero certificate p n h')
addRow('count_lt_count_succ_iff',['p','inst','n'],'ltSuccIff certificate p n')
addRow('count_succ_eq_succ_count_iff',['p','inst','n'],'succEqIff certificate p n')
addRow('count_succ_eq_count_iff',['p','inst','n'],'succZeroIff certificate p n')
addRow('lt_of_count_lt_count',['p','inst','a','b','h'],'reflectLt certificate p a b h')
addRow('count_strict_mono',['p','inst','m','n','hm','hmn'],'strictMono certificate p m n hm hmn')
addRow('count_injective',['p','inst','m','n','hm','hn','h'],'inj certificate p m n hm hn h')
save('.work/fin-functions/plans-natcount.json',JSON.stringify(rows));console.log('planned',rows.length)
