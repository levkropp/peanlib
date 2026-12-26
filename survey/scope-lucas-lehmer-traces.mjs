import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,impl,conj,and,all,every,ex,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain,gen,gens,induct,spec,unpack} from '../tools/calculus.mjs'
import {refl,weaken,change} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {remainder as R} from '../tools/graphs.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,c,d,N,q,sft,v,u,w,i,x,y,p,t,ii,xx,yy,rr,tt]=vars('firstCode firstStride secondCode secondStride length modulus offset start endA endB index value secondValue prevA prevB instIndex instValue instSecond instResult instMod')
const F=x=>add(mul(x,x),sft)
const step=(a,b)=>every([ii,xx],impl(lt(ii,N),E(a,b,ii,xx),ex(rr,and(R(F(xx),q,rr),E(a,b,s(ii),rr)))))
const inv=i=>impl(le(i,N),every([xx,yy],impl(E(a,b,i,xx),E(c,d,i,yy),eq(xx,yy))))
const base=intro(gens([x,y],intros(2,via(v,sameEntry(a,b,0,x,v),sameEntry(c,d,0,v,y)))))
const prev=invoke([xx,yy],[E(a,b,i,xx),E(c,d,i,yy)],eq(xx,yy),[p,t],[],mp(le(i,N),'hyp',weaken(i,N)))
const pA=invoke([ii,xx],[lt(ii,N),E(a,b,ii,xx)],ex(rr,and(R(F(xx),q,rr),E(a,b,s(ii),rr))),[i,p])
const pB=invoke([ii,xx],[lt(ii,N),E(c,d,ii,xx)],ex(rr,and(R(F(xx),q,rr),E(c,d,s(ii),rr))),[i,t])
const [ra,rb]=vars('nextA nextB')
const rEq=apply('remainder_unique',[F(t),q,ra,rb],[change(z=>R(F(z),q,ra),p,t,prev,'hyp'),'hyp'])
const eqNext=via(ra,sameEntry(a,b,s(i),x,ra),rb,rEq,sameEntry(c,d,s(i),rb,y))
const advance=intro(gens([x,y],intros(2,obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(t,E(c,d,i,t),readEntry(c,d,i),obtain(ra,and(R(F(p),q,ra),E(a,b,s(i),ra)),pA,unpack([R(F(p),q,ra),E(a,b,s(i),ra)],'hyp',obtain(rb,and(R(F(t),q,rb),E(c,d,s(i),rb)),pB,unpack([R(F(t),q,rb),E(c,d,s(i),rb)],'hyp',eqNext)))))))))
const final=invoke([xx,yy],[E(a,b,N,xx),E(c,d,N,yy)],eq(xx,yy),[u,w],['hyp','hyp'],mp(le(N,N),spec(ii,inv(ii),N,induct(i,base,advance)),refl(N)))
lemma('scope_ll_trace_unique',[a,b,c,d,N,q,sft,v,u,w],[E(a,b,0,v),E(c,d,0,v),step(a,b),step(c,d),E(a,b,N,u),E(c,d,N,w)],eq(u,w),final)
const ids=['beta_append','scope_ll_trace_unique']
const Fm=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const id='scope_lucas_lehmer_trace';lemma(id,[],[],conj(...ids.map(Fm)),both(use(ids[0]),use(ids[1])))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
