import {vars,v,s,add,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,induct,request,cases,absurd} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,strict,ltLe,unsucc,weaken,change,eqLE,plus,succLe,notLt,conflict} from '../../tools/order.mjs'
import {iff,forward,reverse} from '../../tools/divisibility.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,n,k,i,j,x,y,z]=vars('input stride sum stride2 n k i j x y z')
const steps=(a,b,c,d,n)=>{const [i,x,y]=vars('stepIndex stepInput stepAccum');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),add(y,x))))}
const step=(k,x,y,h0,h1,h2)=>{const [i,u,v]=vars('stepIndex stepInput stepAccum');return invoke([i,u,v],[lt(i,n),entry(a,b,i,u),entry(c,d,i,v)],entry(c,d,s(i),add(v,u)),[k,x,y],[h0,h1,h2])}
const mark=(i)=>entry(a,b,i,1),bit0=i=>entry(a,b,i,0)
const bits=all(i,imp(lt(i,n),imp(neg(mark(i)),bit0(i))))
const down=every([i,j],impl(lt(i,n),le(j,i),mark(i),mark(j)))
const bit=(k)=>{const [i]=vars('index');return invoke([i],[lt(i,n),neg(mark(i))],bit0(i),[k])}
const dn=(k,j,p,q,r)=>{const [i,l]=vars('index earlier');return invoke([i,l],[lt(i,n),le(l,i),mark(i)],mark(l),[k,j],[p,q,r])}
const spec=(k,y)=>{const i=v('index');return every([i],imp(lt(i,k),iff(mark(i),lt(i,y))))}
const inv=(k,y)=>and(le(y,k),spec(k,y))
const goal=k=>{const y=v('sum');return all(y,impl(le(k,n),entry(c,d,k,y),inv(k,y)))}
const ih=(k,x,hi,hx)=>{const y=v('sum');return invoke([y],[le(k,n),entry(c,d,k,y)],inv(k,y),[x],[hi,hx])}
const prev=(k,y,i,h0)=>{const j=v('index');return invoke([j],[lt(j,k)],iff(mark(j),lt(j,y)),[i],[h0])}
const base=gen(y,intros(2,have(eq(y,0),sameEntry(c,d,0,y,0),both(fromEq(y,0,'hyp'),gen(i,intro(absurd(conflict(i,0,'hyp',zero(i)))))))))
const old=weaken(k,n,'hyp')
const kBound=notLt(x,k,intro(mp(lt(x,x),use('lt_irrefl',x),forward(mark(x),lt(x,x),prev(k,x,x,'hyp'),dn(k,x,'hyp',weaken(x,k,'hyp'),'hyp')))))
const allMarked=both(refl(s(k)),gen(i,intro(both(intro('hyp'),intro(dn(k,i,'hyp',unsucc(i,k,'hyp'),'hyp'))))))
const trueCase=have(eq(x,k),eqLE(x,k,'hyp',kBound),
  have(eq(y,add(x,1)),sameEntry(c,d,s(k),y,add(x,1),'hyp',step(k,1,x,'hyp','hyp','hyp')),
    have(eq(y,s(k)),rw(y,add(x,1),'hyp',rw(x,k,'hyp')),change(t=>inv(s(k),t),s(k),y,sym(),allMarked))))
const eqCase=both(intro(absurd(mp(mark(k),'hyp',change(t=>mark(t),i,k,'hyp','hyp')))),
  intro(absurd(conflict(i,x,'hyp',change(t=>le(x,t),k,i,sym(),'hyp')))))
const falseCase=have(bit0(k),bit(k),
  have(eq(y,add(x,0)),sameEntry(c,d,s(k),y,add(x,0),'hyp',step(k,0,x,'hyp','hyp','hyp')),
    have(eq(y,x),rw(y,add(x,0),'hyp'),change(t=>inv(s(k),t),x,y,sym(),both(trans(x,k,s(k),'hyp',use('le_succ',k)),
      gen(i,intro(cases(iff(mark(i),lt(i,x)),eq(i,k),eqCase,prev(k,x,i,strict(i,k,unsucc(i,k,'hyp'),'hyp'))))))))))
const next=gen(y,intros(2,obtain(x,entry(c,d,k,x),readEntry(c,d,k),
  unpack([le(x,k),spec(k,x)],ih(k,x,old,'hyp'),cases(inv(s(k),y),mark(k),trueCase,falseCase)))))
lemma('fin_tally_downward',[a,b,c,d,n],[steps(a,b,c,d,n),entry(c,d,0,0),bits,down],all(k,goal(k)),induct(k,base,next))
const req=request('fin_tally_downward'),lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1],full=req[2]
const task=['pa',['and',app,req[1]],'?'],proof=['library',full[1].filter(e=>!known.has(e[0])),['both',['use','beta_append'],full[2]]]
const typ='∀ {n:Nat} {j:Fin n} (p:Fin n→Prop) [DecidablePred p], (∀ i j:Fin n, j≤i → p i → p j) → (j.val<Peanlib.FinCountClean.count p ↔ p j)'
const rows=[{name:'Fin.lt_card_filter_univ_iff_apply_of_imp',task,proof,ast:task[1],id:'fincount_'+sha(line(task)).slice(0,16),binders:['n','j','p','inst','hp'],normalizedType:typ,host:'Peanlib.FinCountDownward.threshold certificate p j hp',findSupport:true,countSupport:true,downSupport:true}]
save('.work/fin-functions/plans-countdown.json',JSON.stringify(rows));console.log('planned',rows.length)
