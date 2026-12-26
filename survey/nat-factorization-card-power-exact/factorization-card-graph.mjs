import './kummer-graph-helpers.mjs'
import {factorization as Fac,facAt} from './factorization-helpers.mjs'
import {vars,add,s,eq,lt,le,neg,and,conj,imp,impl,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,cases,absurd,left,right} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {samePower,readPower} from '../../tools/recursion.mjs'
import {forward,reverse,iff,dvdLE} from '../../tools/divisibility.mjs'
import {refl,weaken,notLe,change,eqLE,unsucc,zero,conflict,ne} from '../../tools/order.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [p,n,e,i,l,c,a,b,x,y,z,u,v,w,j,k,d,f,ox]=vars('prime n exp i len count code stride value other power u v w j k powerD f priorX')
const powDiv=(p,n,i)=>{const z=vars('power')[0];return all(z,imp(P(p,i,z),dvd(z,n)))}
const low=e=>facAt(n,p,z=>le(i,z))
const powIff=apply('scope_factorization_pow_dvd_iff_le',[p,i,n])
const to=invoke([f],[Fac(n,p,f)],le(i,f),[e],['hyp'],forward(powDiv(p,n,i),low(e),powIff,gen(y,intro(change(z=>dvd(z,n),d,y,samePower(p,i,d,y),'hyp')))))
const from=invoke([y],[P(p,i,y)],dvd(y,n),[d],['hyp'],reverse(powDiv(p,n,i),low(e),powIff,gen(f,intro(change(z=>le(i,z),e,f,apply('scope_factorization_unique',[n,p,e,f]),'hyp')))))
lemma('scope_factorization_power_dvd_exact',[p,n,e,i,d],[Pr(p),neg(eq(n,0)),Fac(n,p,e),P(p,i,d)],iff(dvd(d,n),le(i,e)),both(intro(to),intro(from)))
const stepParts=(i,x,d)=>[P(p,s(i),d),imp(dvd(d,n),E(a,b,s(i),s(x))),imp(neg(dvd(d,n)),E(a,b,s(i),x))]
const stepW=(i,x)=>exists([d],conj(...stepParts(i,x,d)))
const stepPred=every([i,x],impl(lt(i,l),E(a,b,i,x),stepW(i,x)))
const countParts=[E(a,b,0,0),E(a,b,l,c),stepPred]
const countGraph=exists([a,b],conj(...countParts))
const inv=(i,x)=>and(imp(le(i,e),eq(x,i)),imp(le(e,i),eq(x,e)))
const at=i=>{const z=vars('localX')[0];return imp(le(i,l),all(z,imp(E(a,b,i,z),inv(i,z))))}
const baseEq=sameEntry(a,b,0,x,0)
const base=intro(gen(x,intro(both(intro(baseEq),intro(via(0,baseEq,eqLE(0,e,zero(e),'hyp')))))))
const oldI=invoke([u],[E(a,b,i,u)],inv(i,u),[ox],['hyp'],mp(le(i,l),'hyp',weaken(i,l)))
const getStep=invoke([u],[lt(i,l),E(a,b,i,u)],stepW(i,u),[ox],[],spec(j,all(u,impl(lt(j,l),E(a,b,j,u),stepW(j,u))),i))
const powerIff=apply('scope_factorization_power_dvd_exact',[p,n,e,s(i),d])
const oldLo=mp(le(i,e),['left',imp(le(e,i),eq(ox,e)),'hyp'],weaken(i,e))
const oldHi=mp(le(e,i),['right',imp(le(i,e),eq(ox,i)),'hyp'],unsucc(e,i,notLe(s(i),e)))
const yesD=reverse(dvd(d,n),le(s(i),e),powerIff)
const noD=intro(mp(le(s(i),e),'hyp',forward(dvd(d,n),le(s(i),e),powerIff)))
const yesCell=sameEntry(a,b,s(i),x,s(ox),'hyp',mp(dvd(d,n),'hyp',yesD))
const noCell=sameEntry(a,b,s(i),x,ox,'hyp',mp(neg(dvd(d,n)),'hyp',noD))
const yesEq=via(s(ox),yesCell,rw(ox,i,oldLo))
const noEq=via(ox,noCell,oldHi)
const yes=both(intro(yesEq),intro(via(s(i),yesEq,eqLE(s(i),e,'hyp','hyp'))))
const no=both(intro(absurd(mp(le(s(i),e),'hyp','hyp'))),intro(noEq))
const update=have(inv(i,ox),oldI,cases(inv(s(i),x),le(s(i),e),yes,no))
const advance=intro(gen(x,intro(obtain(ox,E(a,b,i,ox),readEntry(a,b,i),obtain(d,conj(...stepParts(i,ox,d)),getStep,unpack(stepParts(i,ox,d),'hyp',update))))))
const terminal=mp(le(e,l),['right',imp(le(l,e),eq(c,l)),invoke([u],[E(a,b,l,u)],inv(l,u),[c],[],mp(le(l,l),spec(j,at(j),l),refl(l)))])
lemma('scope_factorization_card_trace',[p,n,e,l,c],[Pr(p),neg(eq(n,0)),Fac(n,p,e),le(e,l),countGraph],eq(c,e),obtainAll([a,b],conj(...countParts),'hyp',unpack(countParts,'hyp',have(all(i,at(i)),induct(i,base,advance),terminal))))
const ltExp=invoke([u],[Fac(n,p,u)],lt(u,n),[e],[],apply('scope_factorization_lt',[n,p]))
const lbound=unsucc(e,l,change(t=>lt(e,t),n,s(l),sym(),'hyp')) // actual proof replace with prior PA less below
const lboundP=unsucc(e,l,change(t=>lt(e,t),n,s(l),sym(),ltExp))
lemma('scope_factorization_card_n_bound',[p,n,e,l,c],[Pr(p),neg(eq(n,0)),eq(s(l),n),Fac(n,p,e),countGraph],eq(c,e),apply('scope_factorization_card_trace',[p,n,e,l,c],['hyp','hyp','hyp',lboundP,'hyp']))
const boundD=vars('boundPower')[0]
const upper=notLe(s(l),e,intro(conflict(n,boundD,'hyp',dvdLE(boundD,n,reverse(dvd(boundD,n),le(s(l),e),apply('scope_factorization_power_dvd_exact',[p,n,e,s(l),boundD])),'hyp'))))
const exBound=unsucc(e,l,upper)
lemma('scope_factorization_card_power_bound',[p,n,e,l,c,boundD],[Pr(p),neg(eq(n,0)),Fac(n,p,e),P(p,s(l),boundD),lt(n,boundD),countGraph],eq(c,e),apply('scope_factorization_card_trace',[p,n,e,l,c],['hyp','hyp','hyp',exBound,'hyp']))
import {entries} from '../../tools/calculus.mjs'
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_factorization_card_bounds',[],[],and(formula('scope_factorization_card_n_bound'),formula('scope_factorization_card_power_bound')),both(use('scope_factorization_card_n_bound'),use('scope_factorization_card_power_bound')))
const id=process.argv[2]??'scope_factorization_card_bounds',req=request(id),task=[req[0],req[1],'?'],worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/graph-'+id))}}finally{await worker.close()}
