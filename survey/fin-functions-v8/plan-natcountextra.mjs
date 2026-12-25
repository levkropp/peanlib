import './plan-natcount.mjs'
import {vars,v,s,add,lt,le,eq,neg,and,imp,impl,every,all,gen,gens,intro,intros,lemma,use,apply,invoke,obtain,unpack,have,both,mp,sym,via,rw,induct,request,cases,absurd} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,strict,ltLe,unsucc,weaken,change,eqLE,plus,succLe,ne,conflict,posSucc,plusLt} from '../../tools/order.mjs'
import {iff,forward,reverse,addRightCan} from '../../tools/divisibility.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,e,f,g,h,n,k,i,j,x,y,z,u,w,offset,len]=vars('input stride sum stride2 input2 stride3 sum2 stride4 n k i j x y z u w offset len')
const steps=(a,b,c,d,n)=>{const [i,x,y]=vars('stepIndex stepInput stepAccum');return every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(c,d,i,y),entry(c,d,s(i),add(y,x))))}
const bits=every([i,x],impl(lt(i,n),entry(a,b,i,x),le(x,1)))
const mark=(x,i)=>entry(a,b,i,x)
const bit2=all(i,impl(lt(i,n),neg(mark(1,i)),mark(0,i)))
const allMark=(x,k)=>{const i=v('index');return all(i,imp(lt(i,k),mark(x,i)))}
const extreme=(k,y)=>and(iff(eq(y,k),allMark(1,k)),iff(eq(y,0),allMark(0,k)))
const egoal=k=>{const y=v('sum');return all(y,impl(le(k,n),entry(c,d,k,y),extreme(k,y)))}
const eih=(k,u)=>{const y=v('sum');return invoke([y],[le(k,n),entry(c,d,k,y)],extreme(k,y),[u],[weaken(k,n),'hyp'])}
const markAllAt=(x,k,i,h)=>{const j=v('index');return invoke([j],[lt(j,k)],mark(x,j),[i],[h])}
const allExt=(x,k)=>gen(i,intro(cases(mark(x,i),eq(i,k),change(t=>mark(x,t),k,i,sym(),'hyp'),markAllAt(x,k,i,strict(i,k,unsucc(i,k,'hyp'),'hyp')))))
const allSmall=(x,k)=>gen(i,intro(markAllAt(x,s(k),i,ltLe(i,k,s(k),'hyp',use('le_succ',k)))))
const emptyAll=(x)=>gen(i,intro(absurd(conflict(i,0,'hyp',zero(i)))))
const ebase=gen(y,intros(2,have(eq(y,0),sameEntry(c,d,0,y,0),both(both(intro(emptyAll(1)),intro('hyp')),both(intro(emptyAll(0)),intro('hyp'))))))
const diff=mp(eq(0,1),ne(0,1,refl(1)),sameEntry(a,b,k,0,1))
const sumOne=eq(y,add(u,1)),sumZero=eq(y,add(u,0))
const fullOld=iff(eq(u,k),allMark(1,k)),zeroOld=iff(eq(u,0),allMark(0,k))
const fullOne=both(intro(have(eq(u,k),addRightCan(u,k,1,via(y,sym(),via(s(k),'hyp','ring'))),have(allMark(1,k),forward(eq(u,k),allMark(1,k),'hyp','hyp'),allExt(1,k)))),
  intro(have(allMark(1,k),allSmall(1,k),have(eq(u,k),reverse(eq(u,k),allMark(1,k),'hyp','hyp'),rw(y,add(u,1),'hyp',rw(u,k,'hyp'))))))
const zeroOne=both(intro(absurd(conflict(0,add(u,1),change(t=>lt(0,t),s(u),add(u,1),'ring',posSucc(u)),fromEq(add(u,1),0,via(y,sym(),'hyp'))))),
  intro(absurd(mp(eq(0,1),ne(0,1,refl(1)),sameEntry(a,b,k,0,1,markAllAt(0,s(k),k,refl(s(k))),'hyp')))))
const oneCase=have(sumOne,apply('nat_count_coded_step',[a,b,c,d,n,k,1,u,y]),both(fullOne,zeroOne))
const fullZero=both(intro(absurd(conflict(k,s(k),refl(s(k)),change(t=>le(t,k),u,s(k),via(add(u,0),sym('ring'),via(y,sym(),'hyp')), 'hyp')))),
  intro(absurd(mp(eq(0,1),ne(0,1,refl(1)),sameEntry(a,b,k,0,1,'hyp',markAllAt(1,s(k),k,refl(s(k))))))))
const zeroZero=both(intro(have(eq(u,0),via(add(u,0),sym('ring'),via(y,sym(),'hyp')),have(allMark(0,k),forward(eq(u,0),allMark(0,k),'hyp','hyp'),allExt(0,k)))),
  intro(have(allMark(0,k),allSmall(0,k),have(eq(u,0),reverse(eq(u,0),allMark(0,k),'hyp','hyp'),rw(y,add(u,0),'hyp',rw(u,0,'hyp'))))))
const zeroCase=have(mark(0,k),invoke([i],[lt(i,n),neg(mark(1,i))],mark(0,i),[k]),
  have(sumZero,apply('nat_count_coded_step',[a,b,c,d,n,k,0,u,y]),both(fullZero,zeroZero)))
const enext=gen(y,intros(2,obtain(u,entry(c,d,k,u),readEntry(c,d,k),
  have(le(u,k),invoke([j,x],[le(j,n),entry(c,d,j,x)],le(x,j),[k,u],[weaken(k,n),'hyp'],apply('nat_count_coded_bound',[a,b,c,d,n])),
    unpack([fullOld,zeroOld],eih(k,u),cases(extreme(s(k),y),mark(1,k),oneCase,zeroCase))))))
lemma('nat_count_coded_extremes',[a,b,c,d,n],[steps(a,b,c,d,n),entry(c,d,0,0),bits,bit2],all(k,egoal(k)),induct(k,ebase,enext))
const compareInputs=every([i,x,y],impl(lt(i,n),entry(a,b,i,x),entry(e,f,i,y),le(x,y)))
const compAt=(i,x,y)=>{const [j,u,v]=vars('index lhs rhs');return invoke([j,u,v],[lt(j,n),entry(a,b,j,u),entry(e,f,j,v)],le(u,v),[i,x,y])}
const cmpGoal=k=>{const [y,z]=vars('lhs rhs');return every([y,z],impl(le(k,n),entry(c,d,k,y),entry(g,h,k,z),le(y,z)))}
const cmpIH=(k,y,z)=>{const [u,v]=vars('lhs rhs');return invoke([u,v],[le(k,n),entry(c,d,k,u),entry(g,h,k,v)],le(u,v),[y,z],[weaken(k,n),'hyp','hyp'])}
const cmpBase=gens([y,z],intros(3,have(eq(y,0),sameEntry(c,d,0,y,0),have(eq(z,0),sameEntry(g,h,0,z,0),fromEq(y,z,via(0,'hyp',sym()))))))
const cmpNext=gens([y,z],intros(3,
  obtain(x,entry(a,b,k,x),readEntry(a,b,k),
  obtain(w,entry(e,f,k,w),readEntry(e,f,k),
  obtain(u,entry(c,d,k,u),readEntry(c,d,k),
  obtain(i,entry(g,h,k,i),readEntry(g,h,k),
      have(eq(y,add(u,x)),apply('nat_count_coded_step',[a,b,c,d,n,k,x,u,y]),
      have(eq(z,add(i,w)),apply('nat_count_coded_step',[e,f,g,h,n,k,w,i,z]),
        change(t=>le(t,z),add(u,x),y,sym(),change(t=>le(add(u,x),t),add(i,w),z,sym(),plus(u,i,x,w,cmpIH(k,u,i),compAt(k,x,w))))))))))))
lemma('nat_count_coded_compare',[a,b,c,d,e,f,g,h,n],[steps(a,b,c,d,n),steps(e,f,g,h,n),entry(c,d,0,0),entry(g,h,0,0),compareInputs],all(k,cmpGoal(k)),induct(k,cmpBase,cmpNext))
const shifted=(()=>{const [i,x]=vars('shift index shift value'.replace('shift index shift value','j value'));return every([i,x],impl(lt(i,len),entry(e,f,i,x),entry(a,b,add(offset,i),x)))})()
const sh=(i,x,hi,hx)=>{const [j,u]=vars('shiftIndex shiftValue');return invoke([j,u],[lt(j,len),entry(e,f,j,u)],entry(a,b,add(offset,j),u),[i,x],[hi,hx])}
const shiftGoal=k=>{const [y,z]=vars('tail total');return every([y,z],impl(le(k,len),entry(g,h,k,y),entry(c,d,add(offset,k),z),eq(z,add(x,y))))}
const sih=(k,y,z)=>{const [u,v]=vars('tail total');return invoke([u,v],[le(k,len),entry(g,h,k,u),entry(c,d,add(offset,k),v)],eq(v,add(x,u)),[y,z],[weaken(k,len,'hyp'),'hyp','hyp'])}
const shiftBase=gens([y,z],intros(3,have(eq(y,0),sameEntry(g,h,0,y,0),
  have(eq(z,x),sameEntry(c,d,offset,z,x,change(t=>entry(c,d,t,z),add(offset,0),offset,'ring','hyp'),'hyp'),rw(y,0,'hyp',rw(z,x,'hyp'))))))
const offsetLt=change(t=>lt(t,add(offset,len)),add(k,offset),add(offset,k),'ring',change(t=>lt(add(k,offset),t),add(len,offset),add(offset,len),'ring',plusLt(k,len,offset,offset,'hyp',refl(offset))))
const nextWhole=apply('nat_count_coded_step',[a,b,c,d,add(offset,len),add(offset,k),u,i,z],['hyp',offsetLt,sh(k,u,'hyp','hyp'),'hyp',change(t=>entry(c,d,t,z),add(offset,s(k)),s(add(offset,k)),'ring','hyp')])
const shiftFinish=have(eq(i,add(x,w)),sih(k,w,i),
  have(eq(y,add(w,u)),apply('nat_count_coded_step',[e,f,g,h,len,k,u,w,y]),
    have(eq(z,add(i,u)),nextWhole,rw(y,add(w,u),'hyp',rw(z,add(i,u),'hyp',rw(i,add(x,w),'hyp'))))))
const shiftNext=gens([y,z],intros(3,obtain(u,entry(e,f,k,u),readEntry(e,f,k),obtain(w,entry(g,h,k,w),readEntry(g,h,k),obtain(i,entry(c,d,add(offset,k),i),readEntry(c,d,add(offset,k)),shiftFinish)))))
lemma('nat_count_coded_shift',[a,b,c,d,e,f,g,h,offset,len,x],[steps(a,b,c,d,add(offset,len)),steps(e,f,g,h,len),entry(c,d,offset,x),entry(g,h,0,0),shifted],all(k,shiftGoal(k)),induct(k,shiftBase,shiftNext))
const lib=json('pa.json'),known=new Set(lib.map(e=>e[0])),app=lib.find(e=>e[0]==='beta_append')[1]
const names=['nat_count_coded_extremes','nat_count_coded_compare','nat_count_coded_shift'],req=names.map(request)
const custom=[...new Map(req.flatMap(r=>r[2][0]==='library'?r[2][1]:[]).map(e=>[e[0],e])).values()].filter(e=>!known.has(e[0]))
const scripts=req.map(r=>r[2][0]==='library'?r[2][2]:r[2]),formula=req.map(r=>r[1])
const task=['pa',['and',app,formula.reduceRight((r,l)=>['and',l,r])],'?'],proof=['library',custom,['both',['use','beta_append'],scripts.reduceRight((r,l)=>['both',l,r])]]
const rows=[],ns='Peanlib.NatCountExtra.'
function addRow(name,binders,host,normalizedType=null){rows.push({name:'Nat.'+name,task,proof,ast:task[1],id:'natcount_'+sha(line(task)).slice(0,16),binders,normalizedType,host:ns+host,findSupport:true,countSupport:true,natCountSupport:true,natCountExtra:true,rawFirst:!normalizedType,rawBoth:!!normalizedType})}
addRow('count_iff_forall',['p','inst','n'],'full certificate p n')
addRow('count_of_forall',['p','inst','n','h'],'(Peanlib.NatCountExtra.full certificate p n).mpr h')
addRow('count_true',['n'],'(Peanlib.NatCountExtra.full certificate (fun _=>True) n).mpr (fun _ _=>True.intro)')
addRow('count_iff_forall_not',['p','inst','n'],'empty certificate p n')
addRow('count_of_forall_not',['p','inst','n','h'],'(Peanlib.NatCountExtra.empty certificate p n).mpr h')
addRow('count_ne_iff_exists',['p','inst','n'],'nonzero certificate p n')
addRow('count_false',['n'],'(Peanlib.NatCountExtra.empty certificate (fun _=>False) n).mpr (fun _ _ h=>h)')
addRow('count_mono_left',['p','inst','q','inst2','n','hpq'],'compare certificate p q n hpq')
addRow('count_add',['p','inst','a','b'],'addCount certificate p a b')
addRow("count_add'",['p','inst','a','b'],'addCountFlip certificate p a b')
addRow("count_succ'",['p','inst','n'],'succHead certificate p n')
save('.work/fin-functions/plans-natcountextra.json',JSON.stringify(rows));console.log('planned',rows.length)
