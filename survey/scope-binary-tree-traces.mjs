import '../tools/proofs.mjs'
import {entries,vars,s,add,eq,lt,le,neg,impl,conj,all,every,exists,intro,intros,mp,both,lemma,request,use,via,rw,sym,invoke,obtainAll,have,gens,spec,cases,witness,unpack} from '../tools/calculus.mjs'
import {refl,zero,weaken,change,trans,posSucc,succLe,convert} from '../tools/order.mjs'
import {entry as E,either} from '../tools/sequence.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,c,d,e,f,L,i,u,v,w,j,k,n1,n2,l1,l2,h1,h2,ii,uu,vv,ww,rootN,rootL,rootH]=vars('nodeCode nodeStride leafCode leafStride heightCode heightStride length index nodes leaves height leftIndex rightIndex leftNodes rightNodes leftLeaves rightLeaves leftHeight rightHeight instIndex instNodes instLeaves instHeight rootNodes rootLeaves rootHeight')
const N=(i,x)=>E(a,b,i,x),V=(i,x)=>E(c,d,i,x),H=(i,x)=>E(e,f,i,x)
const leaf=(u,v,w)=>conj(eq(u,0),eq(v,1),eq(w,0))
const heightChoice=w=>either(eq(w,s(h1)),eq(w,s(h2)))
const nodeParts=(i,u,v,w)=>[lt(j,i),lt(k,i),N(j,n1),N(k,n2),V(j,l1),V(k,l2),H(j,h1),H(k,h2),eq(u,s(add(n1,n2))),eq(v,add(l1,l2)),heightChoice(w)]
const branch=(i,u,v,w)=>exists([j,k,n1,n2,l1,l2,h1,h2],conj(...nodeParts(i,u,v,w)))
const valid=every([ii,uu,vv,ww],impl(le(ii,L),N(ii,uu),V(ii,vv),H(ii,ww),either(leaf(uu,vv,ww),branch(ii,uu,vv,ww))))
const metric=(u,v,w)=>conj(eq(v,s(u)),lt(0,v),le(w,u))
const prop=i=>every([uu,vv,ww],impl(le(i,L),N(i,uu),V(i,vv),H(i,ww),metric(uu,vv,ww)))
const main=strongInduction(prop,(I,ih)=>{
 const parts=nodeParts(I,u,v,w),lv=leaf(u,v,w),choice=invoke([ii,uu,vv,ww],[le(ii,L),N(ii,uu),V(ii,vv),H(ii,ww)],either(leaf(uu,vv,ww),branch(ii,uu,vv,ww)),[I,u,v,w]);
 const leafEq=via(1,'hyp',rw(u,0,'hyp','ring'))
 const base=unpack([eq(u,0),eq(v,1),eq(w,0)],'hyp',both(leafEq,both(change(z=>lt(0,z),1,v,sym(),posSucc(0)),change(z=>le(z,u),0,w,sym(),zero(u)))))
 const child=(j,n,l,h)=>invoke([uu,vv,ww],[le(j,L),N(j,uu),V(j,vv),H(j,ww)],metric(uu,vv,ww),[n,l,h],[weaken(j,L,trans(s(j),I,L,'hyp','hyp')),'hyp','hyp','hyp'],ih(j,'hyp'))
 const lh=child(j,n1,l1,h1),rh=child(k,n2,l2,h2)
 const lp=[eq(l1,s(n1)),lt(0,l1),le(h1,n1)],rp=[eq(l2,s(n2)),lt(0,l2),le(h2,n2)]
 const outEq=via(add(l1,l2),'hyp',add(s(n1),l2),rw(l1,s(n1),'hyp'),add(s(n1),s(n2)),rw(l2,s(n2),'hyp'),s(s(add(n1,n2))),'ring',rw(s(add(n1,n2)),u,sym()))
 const outPos=change(z=>lt(0,z),s(u),v,sym(outEq),posSucc(u))
 const heightBound=(h,n,p)=>convert(w,u,s(h),s(add(n1,n2)),succLe(h,add(n1,n2),trans(h,n,add(n1,n2),'hyp',witness(p,'ring'))))
 const height=cases(le(w,u),eq(w,s(h1)),heightBound(h1,n1,n2),have(eq(w,s(h2)),mp(neg(eq(w,s(h1))),'hyp','hyp'),heightBound(h2,n2,n1)))
 const end=both(outEq,both(outPos,height))
 const node=obtainAll([j,k,n1,n2,l1,l2,h1,h2],conj(...parts),mp(neg(lv),choice),unpack(parts,'hyp',unpack(lp,lh,unpack(rp,rh,end))))
 return gens([u,v,w],intros(4,cases(metric(u,v,w),lv,base,node)))
})
const final=invoke([uu,vv,ww],[le(L,L),N(L,uu),V(L,vv),H(L,ww)],metric(uu,vv,ww),[rootN,rootL,rootH],[refl(L),'hyp','hyp','hyp'],spec(i,prop(i),L,main))
lemma('scope_binary_tree_metrics',[a,b,c,d,e,f,L,rootN,rootL,rootH],[valid,N(L,rootN),V(L,rootL),H(L,rootH)],metric(rootN,rootL,rootH),final)
const ids=['beta_append','scope_binary_tree_metrics']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const id='scope_binary_tree';lemma(id,[],[],conj(...ids.map(F)),both(use(ids[0]),use(ids[1])))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal,parent:path.slice(0,-1).reduce((a,k)=>a?.[k],proof)}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
