import {vars,v,s,add,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,cases,request} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,trans,ltLe,change,eqLE,notLt} from '../../tools/order.mjs'
import {addRightCan} from '../../tools/divisibility.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,e,f,g,h,n,m,i,j,x,y,u,w]=vars('input1 stride1 sum1 sumstride1 input2 stride2 sum2 sumstride2 n m i j x y u v')
const steps=(a,b,c,d,n,m)=>{const [i,x,y]=vars('i x y');return every([i,x,y],impl(lt(i,n),lt(s(i),m),entry(a,b,i,x),entry(c,d,s(i),y),entry(c,d,i,add(x,y))))}
const last=(a,b,c,d,n,m)=>{const [i,x]=vars('i x');return every([i,x],impl(lt(i,n),eq(s(i),m),entry(a,b,i,x),entry(c,d,i,x)))}
const zeros=(c,d,n,m)=>{const i=v('i');return all(i,impl(le(n,i),lt(i,m),entry(c,d,i,0)))}
const tails=(a,b,c,d,n,m)=>and(steps(a,b,c,d,n,m),and(last(a,b,c,d,n,m),zeros(c,d,n,m)))
const equal=(a,b,c,d,n)=>{const [i,x,y]=vars('i x y');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),eq(x,y)))}
const at=(a,b,c,d,n,m,i,x,y,p,q,r,t)=>{const [j,u,v]=vars('j u v');return invoke([j,u,v],[lt(j,n),lt(s(j),m),entry(a,b,j,u),entry(c,d,s(j),v)],entry(c,d,j,add(u,v)),[i,x,y],[p,q,r,t])}
const final=(a,b,c,d,n,m,i,x,p,q,r)=>{const [j,u]=vars('j u');return invoke([j,u],[lt(j,n),eq(s(j),m),entry(a,b,j,u)],entry(c,d,j,u),[i,x],[p,q,r])}
const same=(a,b,c,d,n,i,x,y,p,q,r)=>{const [j,u,v]=vars('j u v');return invoke([j,u,v],[lt(j,n),entry(a,b,j,u),entry(c,d,j,v)],eq(u,v),[i,x,y],[p,q,r])}
const hb=ltLe(i,n,m,'hyp','hyp')
const yes=obtain(u,entry(c,d,s(i),u),readEntry(c,d,s(i)),obtain(w,entry(g,h,s(i),w),readEntry(g,h,s(i)),
  have(eq(u,w),same(c,d,g,h,m,s(i),u,w,'hyp','hyp','hyp'),
    have(eq(add(x,u),add(y,w)),same(c,d,g,h,m,i,add(x,u),add(y,w),hb,at(a,b,c,d,n,m,i,x,u,'hyp','hyp','hyp','hyp'),at(e,f,g,h,n,m,i,y,w,'hyp','hyp','hyp','hyp')),
      addRightCan(x,y,u,via(add(y,w),'hyp',rw(w,u,sym())))))))
const no=have(eq(s(i),m),eqLE(s(i),m,hb,notLt(s(i),m,'hyp')),
  same(c,d,g,h,m,i,x,y,hb,final(a,b,c,d,n,m,i,x,'hyp','hyp','hyp'),final(e,f,g,h,n,m,i,y,'hyp','hyp','hyp')))
const result=unpack([steps(a,b,c,d,n,m),last(a,b,c,d,n,m),zeros(c,d,n,m)],'hyp',
  unpack([steps(e,f,g,h,n,m),last(e,f,g,h,n,m),zeros(g,h,n,m)],'hyp',
    gens([i,x,y],intros(3,cases(eq(x,y),lt(s(i),m),yes,no)))))
lemma('fin_coded_tail_injective',[a,b,c,d,e,f,g,h,n,m],[le(n,m),tails(a,b,c,d,n,m),tails(e,f,g,h,n,m),equal(c,d,g,h,m)],equal(a,b,e,f,n),result)
const req=request('fin_coded_tail_injective'),old=json('.work/fin-functions/plans-sum.json')[0],lib=json('pa.json'),known=new Set(lib.map(e=>e[0]))
const full=req[2],custom=[...new Map([...old.proof[1],...(full[0]==='library'?full[1]:[])].map(e=>[e[0],e])).values()].filter(e=>!known.has(e[0]))
const task=['pa',['and',old.task[1],req[1]],'?'],proof=['library',custom,['both',old.proof[2],full[0]==='library'?full[2]:full]]
save('.work/fin-functions/semantic-function-plan.json',JSON.stringify({task,proof,id:'finsemantics_'+sha(line(task)).slice(0,16),arithmeticStatement:task[1]}));console.log('semantic function target planned')
