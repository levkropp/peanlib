import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,request} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,ltLe,leLt,strict,conflict,notLe,notLt,unsucc,change,weaken,succLe,eqLE,posSucc} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const [a,b,c,d,n,m,i,j,x,y,z,u,w,t,l,k,p,q]=vars('code stride newCode newStride n m i j x y z u w t l k p q')
const high=x=>add(mul(4,mul(x,x)),10),low=x=>add(mul(4,x),14)
const R=(x,y)=>and(imp(lt(1,x),eq(y,high(x))),imp(le(x,1),eq(y,low(x))))
const rHi=(x,y)=>mp(lt(1,x),left(imp(le(x,1),eq(y,low(x)))))
const rLo=(x,y)=>mp(le(x,1),right(imp(lt(1,x),eq(y,high(x)))),notLt(1,x))
const highG=both(intro('rfl'),intro(absurd(conflict(1,x))))
const lowG=both(intro(absurd(mp(lt(1,x),'hyp'))),intro('rfl'))
lemma('scope_const_step_total',[x],[],ex(y,R(x,y)),cases(ex(y,R(x,y)),lt(1,x),witness(high(x),highG),witness(low(x),lowG)))
lemma('scope_const_step_unique',[x,y,z],[R(x,y),R(x,z)],eq(y,z),cases(eq(y,z),lt(1,x),via(high(x),rHi(x,y),sym(rHi(x,z))),via(low(x),rLo(x,y),sym(rLo(x,z)))))
const sBound=leLt(x,mul(x,x),high(x),use('self_le_square',x),witness(add(mul(3,mul(x,x)),9)))
lemma('scope_const_step_growth',[x,y],[R(x,y)],lt(x,y),cases(lt(x,y),lt(1,x),change(q=>lt(x,q),high(x),y,sym(rHi(x,y)),sBound),change(q=>lt(x,q),low(x),y,sym(rLo(x,y)),witness(add(mul(3,x),13)))))
const rule=(a,b,n)=>{const[i,x,y]=vars('stepIndex currentValue newValue');return every([i,x,y],impl(lt(i,n),E(a,b,i,x),R(x,y),E(a,b,s(i),y)))}
const G=(n,z)=>{const[a,b]=vars('constCode constStride');return exists([a,b],conj(E(a,b,0,0),rule(a,b,n),E(a,b,n,z)))}
const open=(n,z,a,b,p,body)=>obtainAll([a,b],conj(E(a,b,0,0),rule(a,b,n),E(a,b,n,z)),p,unpack([E(a,b,0,0),rule(a,b,n),E(a,b,n,z)],'hyp',body))
const at=(a,b,n,i,x,y,ps=[],d='hyp')=>{const[j,u,w]=vars('instIndex instCurrent instNew');return invoke([j,u,w],[lt(j,n),E(a,b,j,u),R(u,w)],E(a,b,s(j),w),[i,x,y],ps,d)}
const cell0=both(witness(0),witness(0))
lemma('scope_const_zero',[],[],G(0,0),witnesses([0,0],pack(cell0,gens([i,u,w],intros(3,absurd(conflict(i,0,'hyp',zero(i))))),cell0)))
const prevX=sameEntry(c,d,n,x,u,copyEntry(a,b,c,d,s(n),n,x,refl(s(n))),change(t=>E(c,d,t,u),i,n,'hyp','hyp'))
const stepEq=apply('scope_const_step_unique',[x,y,w],['hyp',change(t=>R(t,w),u,x,sym(prevX),'hyp')])
const last=change(t=>E(c,d,s(t),w),n,i,sym(),change(t=>E(c,d,s(n),t),y,w,stepEq,'hyp'))
const prior=have(lt(i,n),strict(i,n,unsucc(i,n)),copyEntry(a,b,c,d,s(n),s(i),w,succLe(s(i),n),at(a,b,n,i,u,w,['hyp',readBack(a,b,c,d,s(n),i,u),'hyp'])))
const extended=gens([i,u,w],intros(3,cases(E(c,d,s(i),w),eq(i,n),last,prior)))
lemma('scope_const_step',[n,x,y],[G(n,x),R(x,y)],G(s(n),y),open(n,x,a,b,'hyp',appendCode(a,b,s(n),y,c,d,witnesses([c,d],pack(copyEntry(a,b,c,d,s(n),0,0,posSucc(n)),extended,'hyp')))))
const stepTotal=x=>apply('scope_const_step_total',[x])
lemma('scope_const_total',[],[],all(n,ex(z,G(n,z))),induct(n,witness(0,use('scope_const_zero')),obtain(x,G(n,x),'hyp',obtain(y,R(x,y),stepTotal(x),witness(y,apply('scope_const_step',[n,x,y]))))))
lemma('scope_const_at_zero',[z],[G(0,z)],eq(z,0),open(0,z,a,b,'hyp',sameEntry(a,b,0,z,0)))
const prefix=gens([i,u,w],intros(3,at(a,b,s(n),i,u,w,[ltLe(i,n,s(n),'hyp',use('le_succ',n))])))
const yEq=sameEntry(a,b,s(n),z,y,'hyp',at(a,b,s(n),n,x,y,[refl(s(n))]))
lemma('scope_const_peel',[n,z],[G(s(n),z)],ex(x,and(G(n,x),R(x,z))),open(s(n),z,a,b,'hyp',obtain(x,E(a,b,n,x),readEntry(a,b,n),obtain(y,R(x,y),stepTotal(x),witness(x,both(witnesses([a,b],pack('hyp',prefix,'hyp')),change(t=>R(x,t),y,z,sym(yEq),'hyp')))))))
const peel=(n,z,x,body,p='hyp')=>obtain(x,and(G(n,x),R(x,z)),apply('scope_const_peel',[n,z],[p]),unpack([G(n,x),R(x,z)],'hyp',body))
const uniq=n=>every([z,w],impl(G(n,z),G(n,w),eq(z,w)))
const baseUnique=gens([z,w],intros(2,via(0,apply('scope_const_at_zero',[z]),sym(apply('scope_const_at_zero',[w])))))
const xEq=invoke([l,k],[G(n,l),G(n,k)],eq(l,k),[x,y])
const after=gens([z,w],intros(2,peel(n,z,x,peel(n,w,y,apply('scope_const_step_unique',[x,z,w],['hyp',change(t=>R(t,w),y,x,sym(xEq),'hyp')])))))
lemma('scope_const_unique',[],[],all(n,uniq(n)),induct(n,baseUnique,after))
const mono=m=>every([n,z,w],impl(lt(n,m),G(n,z),G(m,w),lt(z,w)))
const baseMono=gens([n,z,w],intros(3,absurd(conflict(n,0,'hyp',zero(n)))))
const prevM=unsucc(n,m)
const ePrev=invoke([l,k],[G(m,l),G(m,k)],eq(l,k),[z,x],[change(t=>G(t,z),n,m,'hyp','hyp'),'hyp'],use('scope_const_unique',m))
const stepGrowth=apply('scope_const_step_growth',[x,w])
const monoEq=change(t=>lt(t,w),x,z,sym(ePrev),stepGrowth)
const monoLt=ltLe(z,x,w,invoke([j,l,k],[lt(j,m),G(j,l),G(m,k)],lt(l,k),[n,z,x],['hyp','hyp','hyp']),weaken(x,w,stepGrowth))
const monoStep=gens([n,z,w],intros(3,peel(m,w,x,cases(lt(z,w),eq(n,m),monoEq,have(lt(n,m),strict(n,m,prevM),monoLt)))))
lemma('scope_const_mono',[],[],all(m,mono(m)),induct(m,baseMono,monoStep))
const bad1=invoke([j,l,k],[lt(j,m),G(j,l),G(m,k)],lt(l,k),[n,z,z],['hyp','hyp','hyp'],use('scope_const_mono',m))
const bad2=invoke([j,l,k],[lt(j,n),G(j,l),G(n,k)],lt(l,k),[m,z,z],['hyp','hyp','hyp'],use('scope_const_mono',n))
lemma('scope_const_inj',[n,m,z],[G(n,z),G(m,z)],eq(n,m),cases(eq(n,m),lt(n,m),absurd(mp(lt(z,z),use('lt_irrefl',z),bad1)),cases(eq(n,m),lt(m,n),absurd(mp(lt(z,z),use('lt_irrefl',z),bad2)),eqLE(n,m,notLt(m,n),notLt(n,m)))))
const ids=['scope_const_total','scope_const_inj']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_const_code';lemma(bundle,[],[],conj(...ids.map(form)),both(use(ids[0]),use(ids[1])))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='partrec_const_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
