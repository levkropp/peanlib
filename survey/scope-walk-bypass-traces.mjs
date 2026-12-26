import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,pack,via,sym,rw,lemma,apply,use,have,invoke,request,induct,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,notLe,notLt,strict,conflict,succLe,unsucc,weaken,change,posSucc} from '../tools/order.mjs'
import {entry as E,either,modulus,decomposition} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry,prefix} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const Step=(x,y)=>either(eq(y,s(x)),le(y,x))
const Law=(a,b,n)=>{const [i,x,y]=vars('step previous next');return every([i,x,y],impl(lt(i,n),E(a,b,i,x),E(a,b,s(i),y),Step(x,y)))}
const At=(a,b,n,i,x,y,hs=[])=>{const [j,u,w]=vars('idx pre post');return invoke([j,u,w],[lt(j,n),E(a,b,j,u),E(a,b,s(j),w)],Step(u,w),[i,x,y],hs)}
const Trace=(n,m)=>{const [a,b]=vars('lenCode lenStride');return exists([a,b],conj(E(a,b,0,0),E(a,b,n,m),Law(a,b,n)))}
const [a,b,z,c,n,m,t,i,x,y,k,j,u,w]=vars('code stride newCode newStride count last next index value prev nextIndex auxIdx auxX auxY')
const boundAt=i=>every([x],impl(le(i,n),E(a,b,i,x),le(x,i)))
const base=gen(x,intros(2,fromEq(x,0,sameEntry(a,b,0,x,0))))
const prevBound=invoke([u],[le(i,n),E(a,b,i,u)],le(u,i),[y],[weaken(i,n),'hyp'])
const tr=At(a,b,n,i,y,x)
const advance=gen(x,intros(2,obtain(y,E(a,b,i,y),readEntry(a,b,i),have(le(y,i),prevBound,have(Step(y,x),tr,
  cases(le(x,s(i)),eq(x,s(y)),change(v=>le(v,s(i)),s(y),x,sym(),succLe(y,i)),trans(x,y,s(i),mp(neg(eq(x,s(y))),'hyp'),trans(y,i,s(i),'hyp',use('le_succ',i)))))))))
lemma('scope_bypass_table_bound',[a,b,n],[E(a,b,0,0),Law(a,b,n)],all(i,boundAt(i)),induct(i,base,advance))
const zeroE=both(posSucc(mul(s(0),0)),witness(0,'ring'))
const zeroLaw=gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))
lemma('scope_bypass_trace_zero',[],[],Trace(0,0),witnesses([0,0],pack(zeroE,zeroE,zeroLaw)))
const pref=prefix(a,b,z,c,s(n))
const copy0=copyEntry(a,b,z,c,s(n),0,0,posSucc(n),'hyp')
const copym=copyEntry(a,b,z,c,s(n),n,m,refl(s(n)),'hyp')
const preserve=(idx,val,bound)=>readBack(a,b,z,c,s(n),idx,val,'hyp',bound,'hyp')
const xeq= sameEntry(z,c,n,x,m,change(v=>E(z,c,v,x),i,n,'hyp','hyp'),copym)
const yeq= sameEntry(z,c,s(n),y,t,change(v=>E(z,c,s(v),y),i,n,'hyp','hyp'),'hyp')
const finalStep=change(v=>Step(v,y),m,x,sym(xeq),change(v=>Step(m,v),t,y,sym(yeq),'hyp'))
const oldStep=have(lt(i,n),strict(i,n,unsucc(i,n,'hyp')),At(a,b,n,i,x,y,
  ['hyp',preserve(i,x,trans(s(i),n,s(n),'hyp',use('le_succ',n))),preserve(s(i),y,succLe(s(i),n,'hyp'))]))
const newlaw=gens([i,x,y],intros(3,cases(Step(x,y),eq(i,n),finalStep,oldStep)))
const extendBody=appendCode(a,b,s(n),t,z,c,witnesses([z,c],pack(copy0,'hyp',newlaw)))
lemma('scope_bypass_trace_step',[n,m,t],[Trace(n,m),Step(m,t)],Trace(s(n),t),
  obtainAll([a,b],conj(E(a,b,0,0),E(a,b,n,m),Law(a,b,n)),'hyp',unpack([E(a,b,0,0),E(a,b,n,m),Law(a,b,n)],'hyp',extendBody)))
lemma('scope_bypass_trace_bound',[n,m],[Trace(n,m)],le(m,n),obtainAll([a,b],conj(E(a,b,0,0),E(a,b,n,m),Law(a,b,n)),'hyp',unpack([E(a,b,0,0),E(a,b,n,m),Law(a,b,n)],'hyp',invoke([i,x],[le(i,n),E(a,b,i,x)],le(x,i),[n,m],[refl(n),'hyp'],apply('scope_bypass_table_bound',[a,b,n])))))
const ids=['scope_bypass_trace_zero','scope_bypass_trace_step','scope_bypass_trace_bound']
const full=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_bypass_trace';lemma(bundle,[],[],conj(...ids.map(full)),pack(...ids.map(id=>use(id))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='bypass_trace_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
