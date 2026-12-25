import {vars,v,s,add,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,induct,request,cases,absurd} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,strict,ltLe,unsucc,weaken,change,eqLE,plus,succLe,ne} from '../../tools/order.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,e,f,g,h,n,p,t,k,i,j,x,y,z,u,vv,x1,x2]=vars('code stride sum stride2 code2 stride3 sum2 stride4 n pivot delta k i j x y z u v x1 x2')
const steps=(a,b,c,d,n)=>{const [i,x,y]=vars('stepIndex stepInput stepAccum');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),add(y,x))))}
const step=(a,b,c,d,n,k,x,y,h0,h1,h2)=>{const [i,u,v]=vars('stepIndex stepInput stepAccum');return invoke([i,u,v],[lt(i,n),entry(a,b,i,u),entry(c,d,i,v)],entry(c,d,s(i),add(v,u)),[k,x,y],[h0,h1,h2])}
const relation=(k,x,y)=>and(imp(eq(k,p),eq(x,add(y,t))),imp(neg(eq(k,p)),eq(x,y)))
const inputs=every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(e,f,i,y),relation(i,x,y)))
const inRel=(k,x,y)=>{const [i,u,v]=vars('index lhs rhs');return invoke([i,u,v],[lt(i,n),entry(a,b,i,u),entry(e,f,i,v)],relation(i,u,v),[k,x,y])}
const state=(k,y,z)=>and(imp(le(k,p),eq(z,y)),imp(lt(p,k),eq(z,add(y,t))))
const goal=k=>{const [y,z]=vars('sumL sumR');return every([y,z],impl(le(k,n),entry(g,h,k,y),entry(c,d,k,z),state(k,y,z)))}
const ih=(k,l,r,hi)=>{const [y,z]=vars('sumL sumR');return invoke([y,z],[le(k,n),entry(g,h,k,y),entry(c,d,k,z)],state(k,y,z),[l,r],[hi,'hyp','hyp'])}
const base2=gens([y,z],intros(3,have(eq(y,0),sameEntry(g,h,0,y,0),have(eq(z,0),sameEntry(c,d,0,z,0),
  both(intro(via(0,'hyp',sym())),intro(absurd(mp(lt(p,p),use('lt_irrefl',p),trans(s(p),0,p,'hyp',zero(p))))))))))
const before=imp(le(k,p),eq(u,vv)),after=imp(lt(p,k),eq(u,add(vv,t)))
const atPivot=imp(eq(k,p),eq(x1,add(x2,t))),away=imp(neg(eq(k,p)),eq(x1,x2))
const rewriteEq=rw(z,add(u,x1),'hyp',rw(y,add(vv,x2),'hyp',rw(u,vv,'hyp',rw(x1,x2,'hyp'))))
const leftCase=intro(have(eq(u,vv),mp(le(k,p),'hyp',weaken(k,p,'hyp')),have(eq(x1,x2),mp(neg(eq(k,p)),'hyp',ne(k,p,'hyp')),rewriteEq)))
const equalCase=have(eq(u,vv),mp(le(k,p),'hyp',fromEq(k,p,'hyp')),have(eq(x1,add(x2,t)),mp(eq(k,p),'hyp'),
  rw(z,add(u,x1),'hyp',rw(y,add(vv,x2),'hyp',rw(u,vv,'hyp',rw(x1,add(x2,t),'hyp'))))))
const strictCase=have(eq(u,add(vv,t)),mp(lt(p,k),'hyp',strict(p,k,unsucc(p,k,'hyp'),intro(mp(eq(k,p),'hyp',sym())))),
  have(eq(x1,x2),mp(neg(eq(k,p)),'hyp','hyp'),rw(z,add(u,x1),'hyp',rw(y,add(vv,x2),'hyp',rw(u,add(vv,t),'hyp',rw(x1,x2,'hyp'))))))
const rightCase=intro(cases(eq(z,add(y,t)),eq(k,p),equalCase,strictCase))
const rest=have(eq(y,add(vv,x2)),sameEntry(g,h,s(k),y,add(vv,x2),'hyp',step(e,f,g,h,n,k,x2,vv,'hyp','hyp','hyp')),
  have(eq(z,add(u,x1)),sameEntry(c,d,s(k),z,add(u,x1),'hyp',step(a,b,c,d,n,k,x1,u,'hyp','hyp','hyp')),
    both(leftCase,rightCase)))
const next=gens([y,z],intros(3,
  obtain(x1,entry(a,b,k,x1),readEntry(a,b,k),
  obtain(x2,entry(e,f,k,x2),readEntry(e,f,k),
  obtain(u,entry(c,d,k,u),readEntry(c,d,k),
  obtain(vv,entry(g,h,k,vv),readEntry(g,h,k),
    unpack([before,after],ih(k,vv,u,weaken(k,n,'hyp')),
      unpack([atPivot,away],inRel(k,x1,x2),rest))))))))
lemma('fin_tally_single_delta',[a,b,c,d,e,f,g,h,n,p,t],[steps(a,b,c,d,n),steps(e,f,g,h,n),entry(c,d,0,0),entry(g,h,0,0),inputs],all(k,goal(k)),induct(k,base2,next))
const zall=all(i,imp(lt(i,n),entry(a,b,i,0)))
const zeroGoal=k=>{const y=v('sum');return all(y,impl(le(k,n),entry(c,d,k,y),eq(y,0)))}
const zg=(k,y,h0)=>{const x=v('sum');return invoke([x],[le(k,n),entry(c,d,k,x)],eq(x,0),[y],[h0,'hyp'])}
const allz=i=>{const j=v('index');return invoke([j],[lt(j,n)],entry(a,b,j,0),[i])}
lemma('fin_tally_zero',[a,b,c,d,n],[steps(a,b,c,d,n),entry(c,d,0,0),zall],all(k,zeroGoal(k)),induct(k,gen(y,intros(2,sameEntry(c,d,0,y,0))),
  gen(y,intros(2,obtain(x,entry(c,d,k,x),readEntry(c,d,k),have(eq(x,0),zg(k,x,weaken(k,n,'hyp')),
    have(eq(y,add(x,0)),sameEntry(c,d,s(k),y,add(x,0),'hyp',step(a,b,c,d,n,k,0,x,'hyp',allz(k),'hyp')),rw(y,add(x,0),'hyp',rw(x,0,'hyp')))))))))
const req=request('fin_tally_single_delta'),req2=request('fin_tally_zero'),lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1],full=req[2],full2=req2[2]
const task=['pa',['and',app,['and',req[1],req2[1]]],'?'],proof=['library',[...new Map([...full[1],...full2[1]].filter(e=>!known.has(e[0])).map(e=>[e[0],e])).values()],['both',['use','beta_append'],['both',full[2],full2[2]]]]
const rows=[],ns='Peanlib.FinSumClean.',tail=ns+'tailSum'
function addRow(name,binders,normalizedType,host){rows.push({name:'Fin.'+name,task,proof,ast:task[1],id:'finsum_'+sha(line(task)).slice(0,16),binders,normalizedType,host:ns+host,findSupport:true,countSupport:true,sumSupport:true})}
addRow('accumulate_rec',['i','n','m','hi','hm','t'],'∀ {i n m:Nat} (hi:i<n) (hm:i+1<m) (t:Fin n→Nat), '+tail+' t i=t ⟨i,hi⟩+'+tail+' t (i+1)','tailRec certificate t i hi')
addRow('accumulate_last',['i','n','m','hi','hm','t','ht'],'∀ {i n m:Nat} (hi:i<n) (hm:m=i+1) (t:Fin n→Nat), (∀ j:Fin n,m≤j.val→t j=0)→'+tail+' t i=t ⟨i,hi⟩','tailLast certificate t i hi hm ht')
save('.work/fin-functions/plans-sum.json',JSON.stringify(rows));console.log('planned',rows.length)
