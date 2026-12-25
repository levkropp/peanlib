import {vars,v,s,add,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,induct,request} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,strict,ltLe,unsucc,weaken,change,eqLE,plus,succLe} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,e,f,g,h,n,i,j,x,y,z,u,vv,w]=vars('oldCode oldStride oldSums sumStride tailCode tailStride tailSums tailSumStride n i j x y z input old tail')
const steps=(a,b,c,d,n)=>{const [i,x,y]=vars('stepIndex stepInput stepAccum');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),add(y,x))))}
const step=(a,b,c,d,n,i,x,y,hi,hx,hy,d0)=>{const [j,u,v]=vars('stepIndex stepInput stepAccum');return invoke([j,u,v],[lt(j,n),entry(a,b,j,u),entry(c,d,j,v)],entry(c,d,s(j),add(v,u)),[i,x,y],[hi,hx,hy],d0)}
const shifted=(a,b,e,f,n)=>{const [i,x]=vars('shiftIndex shiftValue');return every([i,x],impl(lt(i,n),entry(e,f,i,x),entry(a,b,s(i),x)))}
const sh=(i,x,hi,hx)=>{const [j,u]=vars('shiftIndex shiftValue');return invoke([j,u],[lt(j,n),entry(e,f,j,u)],entry(a,b,s(j),u),[i,x],[hi,hx])}
const goal=i=>{const [y,z]=vars('y z');return every([y,z],impl(le(i,n),entry(g,h,i,y),entry(c,d,s(i),z),eq(z,add(x,y))))}
const facts=[steps(a,b,c,d,s(n)),steps(e,f,g,h,n),entry(c,d,0,0),entry(g,h,0,0),entry(a,b,0,x),shifted(a,b,e,f,n)]
const base=gens([y,z],intros(3,
  have(eq(y,0),sameEntry(g,h,0,y,0),have(eq(z,add(0,x)),sameEntry(c,d,1,z,add(0,x),'hyp',step(a,b,c,d,s(n),0,x,0,ltLe(0,1,s(n),refl(1),succLe(0,n,zero(n))),'hyp','hyp')),rw(y,0,'hyp',rw(z,add(0,x),'hyp'))))))
const ih=(i,l,r,hi)=>{const [y,z]=vars('y z');return invoke([y,z],[le(i,n),entry(g,h,i,y),entry(c,d,s(i),z)],eq(z,add(x,y)),[l,r],[hi,'hyp','hyp'])}
const next=gens([y,z],intros(3,
  obtain(u,entry(e,f,i,u),readEntry(e,f,i),
  obtain(vv,entry(g,h,i,vv),readEntry(g,h,i),
  obtain(w,entry(c,d,s(i),w),readEntry(c,d,s(i)),
  have(eq(w,add(x,vv)),ih(i,vv,w,weaken(i,n)),
  have(eq(y,add(vv,u)),sameEntry(g,h,s(i),y,add(vv,u),'hyp',step(e,f,g,h,n,i,u,vv,'hyp','hyp','hyp')),
  have(eq(z,add(w,u)),sameEntry(c,d,s(s(i)),z,add(w,u),'hyp',step(a,b,c,d,s(n),s(i),u,w,succLe(s(i),n,'hyp'),sh(i,u,'hyp','hyp'),'hyp')),
  rw(y,add(vv,u),'hyp',rw(z,add(w,u),'hyp',rw(w,add(x,vv),'hyp')))))))))))
lemma('fin_tally_head_shift',[a,b,c,d,e,f,g,h,n,x],facts,all(i,goal(i)),induct(i,base,next))
const req=request('fin_tally_head_shift'),lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1],full=req[2]
const task=['pa',['and',app,req[1]],'?'],proof=['library',full[1].filter(e=>!known.has(e[0])),['both',['use','beta_append'],full[2]]]
const rows=[]
const typ='∀ {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p], '
const ns='Peanlib.FinCountClean.'
const count=ns+'count'
const zeroFin='(⟨0,Nat.succ_pos n⟩ : Fin (n+1))',tail=count+' (fun i:Fin n=>p i.succ)'
function addRow(name,statement,host){rows.push({name:'Fin.'+name,task,proof,ast:task[1],id:'fincount_'+sha(line(task)).slice(0,16),binders:['n','p','inst'],normalizedType:typ+statement,host:ns+host,countSupport:true,findSupport:true})}
addRow('card_filter_univ_succ',count+' p=if p '+zeroFin+' then '+tail+'+1 else '+tail,'succCount certificate p')
addRow("card_filter_univ_succ'",count+' p=(if p '+zeroFin+' then 1 else 0)+'+tail,'succCountPrime certificate p')
save('.work/fin-functions/plans-count.json',JSON.stringify(rows));console.log('planned',rows.length)
