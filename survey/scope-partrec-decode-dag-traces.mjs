import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,every,all,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,lemma,apply,use,request,witness,witnesses,obtain,obtainAll,unpack,have,invoke,congr,via,rw,sym,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,trans,notLt,change,convert,plus,unsucc,cancelLt,conflict,weaken} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const [a,b,p,t]=vars('leftCode rightCode pairing tag')
const Pair=(a,b,p)=>and(imp(lt(a,b),eq(p,add(mul(b,b),a))),imp(le(b,a),eq(p,add(add(mul(a,a),a),b))))
const pSmall=(a,b,p)=>mp(lt(a,b),left(imp(le(b,a),eq(p,add(add(mul(a,a),a),b)))))
const pLarge=(a,b,p)=>mp(le(b,a),right(imp(lt(a,b),eq(p,add(mul(b,b),a)))),notLt(a,b))
const sq=b=>mul(b,b)
const small=b=>add(sq(b),a),large=a=>add(add(sq(a),a),b)
const lowA=change(q=>le(a,q),small(b),p,sym(pSmall(a,b,p)),witness(sq(b)))
const lowB=change(q=>le(b,q),small(b),p,sym(pSmall(a,b,p)),trans(b,sq(b),small(b),use('self_le_square',b),witness(a)))
const highA=change(q=>le(a,q),large(a),p,sym(pLarge(a,b,p)),witness(add(sq(a),b)))
const highB=change(q=>le(b,q),large(a),p,sym(pLarge(a,b,p)),witness(add(sq(a),a)))
lemma('scope_code_pair_bounds',[a,b,p],[Pair(a,b,p)],and(le(a,p),le(b,p)),cases(and(le(a,p),le(b,p)),lt(a,b),both(lowA,lowB),both(highA,highB)))
const pTag=add(mul(2,mul(2,p)),4)
const cTag=add(mul(2,add(mul(2,p),1)),4)
const rTag=add(add(mul(2,mul(2,p)),1),4)
const fTag=add(add(mul(2,add(mul(2,p),1)),1),4)
const smallPair=apply('scope_code_pair_bounds',[a,b,p])
function bound(id,code,extra){
const big=witness(add(mul(3,p),extra))
lemma(id,[a,b,p],[Pair(a,b,p)],and(lt(a,code),lt(b,code)),both(leLt(a,p,code,left(le(b,p),smallPair),big),leLt(b,p,code,right(le(a,p),smallPair),big)))
}
bound('scope_code_pair_tag',pTag,3)
bound('scope_code_comp_tag',cTag,5)
bound('scope_code_prec_tag',rTag,4)
lemma('scope_code_rfind_tag',[p],[],lt(p,fTag),witness(add(mul(3,p),6)))

import {division as Div,sqrt as Sqrt} from '../tools/graphs.mjs'
import {readRoot,lowerRoot,upperRoot} from '../tools/sqrt.mjs'
import {forward,reverse} from '../tools/divisibility.mjs'
import {tabulate,tabulated,valid} from '../tools/tabulate.mjs'
{
const [a,b,p,m,k,r,d,q,u,x,y,n,i,j,z,h,f,g]=vars('pairLeft pairRight packed payload root residual delta quot secondQ bit1 bit2 offset code index final other h f g')
const pSmall=both(intro('rfl'),intro(absurd(conflict(a,b))))
const pLarge=both(intro(absurd(mp(lt(a,b),'hyp'))),intro('rfl'))
lemma('scope_code_pair_total',[a,b],[],ex(p,Pair(a,b,p)),cases(ex(p,Pair(a,b,p)),lt(a,b),witness(add(mul(b,b),a),pSmall),witness(add(add(mul(a,a),a),b),pLarge)))
const lowCase=witnesses([r,k],both(intro(sym()),intro(absurd(conflict(r,k)))))
const remEq=via(add(mul(k,k),add(k,d)),'ring',add(mul(k,k),r),rw(add(k,d),r,'hyp'),'hyp')
const fromRoot=convert(s(add(d,add(mul(k,k),k))),add(s(k),add(mul(k,k),k)),s(m),mul(s(k),s(k)),upperRoot(m,k),via(s(add(add(mul(k,k),k),d)),'ring',congr(u,s(u),add(add(mul(k,k),k),d),m,remEq)),'ring')
const dLe=unsucc(d,k,cancelLt(d,s(k),add(mul(k,k),k),fromRoot))
const highCase=obtain(d,eq(add(k,d),r),notLt(r,k),have(le(d,k),dLe,witnesses([k,d],both(intro(absurd(conflict(k,d))),intro(sym(remEq))))))
lemma('scope_code_pair_surj',[m],[],exists([a,b],Pair(a,b,m)),readRoot(m,k,obtain(r,eq(add(mul(k,k),r),m),lowerRoot(m,k),cases(exists([a,b],Pair(a,b,m)),lt(r,k),lowCase,highCase))))
const expanded=add(add(mul(4,m),mul(2,y)),x)
const div1eq=right(lt(x,2),'hyp'),div2eq=right(lt(y,2),'hyp')
const payloadEq=via(add(mul(2,q),x),sym(div1eq),rw(q,add(mul(2,m),y),sym(div2eq),'ring'))
const node=add(n,4)
const mLt=change(t=>lt(m,add(t,4)),expanded,n,sym(payloadEq),witness(add(add(mul(3,m),mul(2,y)),add(x,3))))
const pBounds=apply('scope_code_pair_bounds',[a,b,m])
const aLt=leLt(a,m,node,left(le(b,m),pBounds),mLt),bLt=leLt(b,m,node,right(le(a,m),pBounds),mLt)
const tagA=add(mul(2,mul(2,m)),4),tagB=add(mul(2,add(mul(2,m),1)),4),tagC=add(add(mul(2,mul(2,m)),1),4),tagD=add(add(mul(2,add(mul(2,m),1)),1),4)
const tag=(r,s,t)=>impl(eq(x,r),eq(y,s),eq(add(n,4),t))
const tagProof=(r,s,t)=>intros(2,via(add(expanded,4),congr(u,add(u,4),n,expanded,payloadEq),rw(x,r,'hyp',rw(y,s,'hyp','ring'))))
const facts=conj(lt(m,node),lt(a,node),lt(b,node),tag(0,0,tagA),tag(0,1,tagB),tag(1,0,tagC),tag(1,1,tagD))
lemma('scope_decode_fields',[n,q,m,x,y,a,b],[Div(n,2,q,x),Div(q,2,m,y),Pair(a,b,m)],facts,pack(mLt,aLt,bLt,tagProof(0,0,tagA),tagProof(0,1,tagB),tagProof(1,0,tagC),tagProof(1,1,tagD)))
const frame=(i,z)=>{const[n,q,m,x,y,a,b]=vars('rowOffset rowQ rowM rowBitX rowBitY rowChildA rowChildB');return and(imp(lt(i,4),eq(z,0)),imp(le(4,i),exists([n,q,m,x,y,a,b],conj(eq(add(n,4),i),Div(n,2,q,x),Div(q,2,m,y),Pair(a,b,m),Pair(q,m,z),lt(m,i),lt(a,i),lt(b,i)))))}
const totalSmall=witness(0,both(intro('rfl'),intro(absurd(conflict(i,4)))))
const nodeEq=via(add(4,n),'ring','hyp')
const decFacts=apply('scope_decode_fields',[n,q,m,x,y,a,b])
const boundM=change(t=>lt(m,t),node,i,nodeEq,left(conj(lt(a,node),lt(b,node),tag(0,0,tagA),tag(0,1,tagB),tag(1,0,tagC),tag(1,1,tagD)),decFacts))
const boundA=change(t=>lt(a,t),node,i,nodeEq,left(conj(lt(b,node),tag(0,0,tagA),tag(0,1,tagB),tag(1,0,tagC),tag(1,1,tagD)),right(lt(m,node),decFacts)))
const boundB=change(t=>lt(b,t),node,i,nodeEq,left(conj(tag(0,0,tagA),tag(0,1,tagB),tag(1,0,tagC),tag(1,1,tagD)),right(lt(a,node),right(lt(m,node),decFacts))))
const packed=witness(z,both(intro(absurd(mp(lt(i,4),'hyp'))),intro(witnesses([n,q,m,x,y,a,b],pack(nodeEq,'hyp','hyp','hyp','hyp',boundM,boundA,boundB)))))
const makeFrame=obtainAll([q,x],Div(n,2,q,x),apply('division_total',[n,2],[witness(1)]),obtainAll([m,y],Div(q,2,m,y),apply('division_total',[q,2],[witness(1)]),obtainAll([a,b],Pair(a,b,m),apply('scope_code_pair_surj',[m]),obtain(z,Pair(q,m,z),apply('scope_code_pair_total',[q,m]),packed))))
const totalLarge=obtain(n,eq(add(4,n),i),notLt(i,4),makeFrame)
lemma('scope_decode_frame_total',[i],[],ex(z,frame(i,z)),cases(ex(z,frame(i,z)),lt(i,4),totalSmall,totalLarge))
tabulate('scope_decode_frame_tabulate',[],frame)
lemma('scope_decode_dag_total',[n],[],exists([a,b],valid(frame,a,b,n)),tabulated('scope_decode_frame_tabulate',[],frame,n,gen(j,intro(use('scope_decode_frame_total',j)))))
}
const ids=['scope_decode_fields','scope_decode_frame_total','scope_decode_dag_total']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_decode_dag';lemma(bundle,[],[],conj(...ids.map(form)),both(use(ids[0]),both(use(ids[1]),use(ids[2]))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='partrec_decode_dag_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
